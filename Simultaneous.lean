-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import ResidueBarrier

@[expose] public section
namespace YYTbit.ResidueBarrier
variable {R ι : Type*} [CommRing R]

/-- One translate for each finite sieve, with the same translate for all its places. -/
def Admissible (z : R) (a : ι → R) : Prop :=
  ∀ S : Finset (Ideal R), (∀ M ∈ S, M.IsMaximal) →
    ∃ b : R, ∀ M ∈ S, ∀ i, b + z * a i ∉ M

theorem admissible_of_local {z : R} {a : ι → R}
    (h : ∀ M : Ideal R, M.IsMaximal → ∃ b : R, ∀ i, b + z * a i ∉ M) :
    Admissible z a := by
  classical
  intro S hS
  let J : S → Ideal R := Subtype.val
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro x y hxy
    let : (J x).IsMaximal := hS x x.property
    let : (J y).IsMaximal := hS y y.property
    exact Ideal.isCoprime_of_isMaximal (fun e : J x = J y => hxy (Subtype.ext e))
  choose c h' using fun M : S => h (J M) (hS M M.property)
  obtain ⟨q,hq⟩ := (Ideal.quotientInfRingEquivPiQuotient J hc).surjective
    (fun M => Ideal.Quotient.mk (J M) (c M))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨b,fun M hM i hbad => ?_⟩
  let N : S := ⟨M,hM⟩
  have hb : Ideal.Quotient.mk M b = Ideal.Quotient.mk M (c N) := congrFun hq N
  apply h' N i
  change c N + z * a i ∈ M
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, ← hb, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hbad

theorem Admissible.fits {z : R} {a : ι → R} {F : Type*} [Field F]
    (h : Admissible z a) (φ : R →+* F) (hs : Function.Surjective φ) :
    Fits φ z a := by
  classical
  have hm := RingHom.ker_isMaximal_of_surjective φ hs
  obtain ⟨b,hb⟩ := h {RingHom.ker φ} (by simpa using hm)
  exact ⟨b,fun i => hb _ (Finset.mem_singleton_self _) i⟩

/-- A local failure produces a finite quotient no larger than the index set. -/
theorem small_quotient_of_failure {F : Type*} [Field F] [Fintype ι]
    (φ : R →+* F) (hs : Function.Surjective φ) {z : R} {a : ι → R}
    (h : ¬ Fits φ z a) :
    ∃ _ : Fintype F, Fintype.card F ≤ Fintype.card ι := by
  unfold Fits at h
  push Not at h
  have hf : Function.Surjective (fun i => -(φ z * φ (a i))) := by
    intro w
    obtain ⟨b,rfl⟩ := hs w
    obtain ⟨i,hi⟩ := h b
    rw [map_add,map_mul] at hi
    exact ⟨i,(eq_neg_of_add_eq_zero_left hi).symm⟩
  let := Finite.of_surjective _ hf
  let := Fintype.ofFinite F
  exact ⟨inferInstance,Fintype.card_le_of_surjective _ hf⟩

/-- Applicable to arbitrary commutative rings, including rings with infinite residue fields. -/
theorem admissible_iff_minimal [Fintype ι] {z : R} {a : ι → R} (ha : UnitClique a) :
    Admissible z a ↔ ∀ M : Ideal R, M.IsMaximal →
      ∀ [Fintype (R ⧸ M)], Fintype.card (R ⧸ M) = Fintype.card ι → z ∈ M := by
  constructor
  · intro h M hm inst he
    let : Field (R ⧸ M) := Ideal.Quotient.field M
    have hf := h.fits (Ideal.Quotient.mk M) Ideal.Quotient.mk_surjective
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (((fits_iff _ Ideal.Quotient.mk_surjective ha).mp hf).resolve_right (by omega))
  · intro h
    apply admissible_of_local
    intro M hm
    let : Field (R ⧸ M) := Ideal.Quotient.field M
    let φ := Ideal.Quotient.mk M
    have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective
    have hf : Fits φ z a := by
      by_contra hbad
      obtain ⟨inst,hq⟩ := small_quotient_of_failure φ hs hbad
      have he := le_antisymm hq (clique_bound φ ha)
      exact hbad ((fits_iff φ hs ha).mpr (Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (h M hm he))))
    obtain ⟨b,hb⟩ := hf
    exact ⟨b, fun i hi => hb i (Ideal.Quotient.eq_zero_iff_mem.mpr hi)⟩

#print axioms admissible_iff_minimal
end YYTbit.ResidueBarrier
