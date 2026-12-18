import Poc.Amm

theorem mul_le_of_le_div {m a s r : Nat} (h : m ≤ a * s / r) :
    m * r ≤ a * s := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  · exact (Nat.le_div_iff_mul_le hr).mp h

theorem payout_le {m r a s : Nat} (h : m * r ≤ a * s) :
    m * (r + a) / (s + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  have h1 : m * (r + a) = m * r + m * a := Nat.mul_add m r a
  have h2 : (s + m) * a = a * s + m * a := by
    rw [Nat.add_mul, Nat.mul_comm s a]
  omega

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have h0 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1
        = Nat.sqrt (a0 * a1) * a0 / Nat.sqrt (a0 * a1) := by
      simp [addLiq, removeLiq, hs, hr0]
    have h1 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2
        = Nat.sqrt (a0 * a1) * a1 / Nat.sqrt (a0 * a1) := by
      simp [addLiq, removeLiq, hs, hr1]
    constructor
    · rw [h0]
      rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · simp [hm]
      · rw [Nat.mul_div_cancel_left a0 hm]
        exact Nat.le_refl a0
    · rw [h1]
      rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hm | hm
      · simp [hm]
      · rw [Nat.mul_div_cancel_left a1 hm]
        exact Nat.le_refl a1
  · have h0 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r0 + a0)
          / (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
      simp [addLiq, removeLiq, hs]
    have h1 : (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * (p.r1 + a1)
          / (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)) := by
      simp [addLiq, removeLiq, hs]
    constructor
    · rw [h0]
      exact payout_le (mul_le_of_le_div (Nat.min_le_left _ _))
    · rw [h1]
      exact payout_le (mul_le_of_le_div (Nat.min_le_right _ _))
