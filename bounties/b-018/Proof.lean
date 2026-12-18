import LeanMultisig.Model.Proofs

open LeanMultisig.Model LeanMultisig.Model.Proofs

theorem approve_approved_mem (ms : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalApprove ms p member now = .ok p') :
    ∀ k ∈ p'.approved, k = member ∨ k ∈ p.approved := by
  intro k hk
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact (mem_insertKeySorted member k p.approved).mp hk
  | _ => rw [hst] at h; cases h

theorem reject_approved_mem (ms : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject ms p member now = .ok p') :
    ∀ k ∈ p'.approved, k ∈ p.approved := by
  intro k hk
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      exact mem_removeKey_imp member k p.approved hk
  | _ => rw [hst] at h; cases h

theorem reject_not_approved (ms : Multisig) (p p' : Proposal) (member : Pubkey) (now : Int)
    (h : proposalReject ms p member now = .ok p') :
    ∀ ts, p'.status ≠ .approved ts := by
  intro ts happ
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active t0 =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      dsimp only at happ
      split at happ
      · cases happ
      · cases happ
  | _ => rw [hst] at h; cases h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Invariant preserved by one vote.
  have step : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
      q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2
       else proposalReject ms q v.2.1 v.2.2) = .ok q' →
      q'.approved.Nodup ∧ q'.rejected.Nodup ∧ (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q'.status = .approved t → ms.threshold ≤ q'.approved.length) := by
    intro q q' v hq hstep
    obtain ⟨hndA, hndR, hdisj, hvote, _hthr⟩ := hq
    cases hv : v.1 with
    | true =>
        simp only [hv, ↓reduceIte] at hstep
        obtain ⟨h1, h2, h3⟩ :=
          proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro k hk
          cases approve_approved_mem ms q q' v.2.1 v.2.2 hstep k hk with
          | inl hkm =>
              subst hkm
              exact (proposalApprove_requires_vote ms q q' v.2.1 v.2.2 hstep).2
          | inr hkq => exact hvote k hkq
        · intro t ht
          exact proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 t hstep ht
    | false =>
        simp only [hv] at hstep
        obtain ⟨h1, h2, h3⟩ :=
          proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
        refine ⟨h1, h2, h3, ?_, ?_⟩
        · intro k hk
          exact hvote k (reject_approved_mem ms q q' v.2.1 v.2.2 hstep k hk)
        · intro t ht
          exact absurd ht (reject_not_approved ms q q' v.2.1 v.2.2 hstep t)
  -- Invariant preserved by a whole run of votes.
  have run : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      q.approved.Nodup ∧ q.rejected.Nodup ∧ (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
        (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q = .ok q' →
      q'.approved.Nodup ∧ q'.rejected.Nodup ∧ (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q'.status = .approved t → ms.threshold ≤ q'.approved.length) := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hq h
        cases h
        exact hq
    | cons v vs ih =>
        intro q q' hq h
        simp only [List.foldlM_cons] at h
        cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
            else proposalReject ms q v.2.1 v.2.2) with
        | error e =>
            rw [hstep] at h
            cases h
        | ok q1 =>
            rw [hstep] at h
            dsimp only [bind, Except.bind] at h
            exact ih q1 q' (step q q1 v hq hstep) h
  -- The created proposal starts Active with empty vote lists.
  have h0 : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ha0, hr0, hs0⟩ := h0
  have hinit : p0.approved.Nodup ∧ p0.rejected.Nodup ∧
      (∀ k, k ∈ p0.approved → k ∉ p0.rejected) ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ t, p0.status = .approved t → ms.threshold ≤ p0.approved.length) := by
    refine ⟨by rw [ha0]; exact List.nodup_nil, by rw [hr0]; exact List.nodup_nil,
      ?_, ?_, ?_⟩
    · intro k hk; rw [ha0] at hk; cases hk
    · intro k hk; rw [ha0] at hk; cases hk
    · intro t ht; rw [hs0] at ht; cases ht
  obtain ⟨hnd, _hndR, _hdisj, hvote, hthr⟩ := run votes p0 p hinit hrun
  exact ⟨hnd, hvote, hthr ts happ⟩
