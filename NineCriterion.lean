-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import SevenCover

@[expose] public section
open Finset Polynomial
namespace YYTbit.PrimePower.Nine
open YYTbit.ResidueBarrier
noncomputable section
local instance primeN19 : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev Place := R →+* F

theorem onto_place (φ : Place) : Function.Surjective φ :=
  fun w => ⟨w.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

theorem finite_places : Finite Place := by
  apply Finite.of_injective (fun φ : Place => φ (ξ 3 1))
  intro φ ψ h
  exact AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) h

theorem kernel_injective : Function.Injective (fun φ : Place => RingHom.ker φ) := by
  intro φ ψ h
  change RingHom.ker φ = RingHom.ker ψ at h
  apply RingHom.ext
  intro x
  have hx : x - ((φ x).val : R) ∈ RingHom.ker ψ := by
    rw [← h,RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hx
  exact hx.symm

/-- Interpolate a centre independently at each of the finitely many places over 19. -/
theorem interpolate (c : Place → F) : ∃ a : R, ∀ φ : Place, φ a = c φ := by
  classical
  let : Finite Place := finite_places
  let J : Place → Ideal R := fun φ => RingHom.ker φ
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro φ ψ hne
    let : (J φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ (onto_place φ)
    let : (J ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ (onto_place ψ)
    exact Ideal.isCoprime_of_isMaximal (kernel_injective.ne hne)
  obtain ⟨q,hq⟩ := (Ideal.quotientInfRingEquivPiQuotient J hc).surjective
    (fun φ => Ideal.Quotient.mk (J φ) ((c φ).val : R))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨b, fun φ => ?_⟩
  have h : Ideal.Quotient.mk (J φ) b = Ideal.Quotient.mk (J φ) ((c φ).val : R) :=
    congrFun hq φ
  have hm : b - ((c φ).val : R) ∈ RingHom.ker φ := by
    change _ ∈ J φ
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,h,sub_self]
  rwa [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hm

/-- The next possible nonramified cardinal after 19 is 37, since 28 is not a prime power. -/
theorem only_nineteen {q : ℕ} (h : 1 < q) (hp : IsPrimePow q)
    (hd : 9 ∣ q-1) (hs : q ≤ 36) : q = 19 := by
  have ht : q ≠ 10 := by rintro rfl; exact (by decide : ¬IsPrimePow 10) hp
  have hu : q ≠ 28 := by rintro rfl; exact (by decide : ¬IsPrimePow 28) hp
  omega

theorem two_place_criterion {ι : Type*} [Fintype ι] (a : ι → R) (hs : Fintype.card ι ≤ 36) :
    Admissible 1 a ↔ (∃ β : ZMod 3, ∀ i, β + ρ 3 1 (a i) ≠ 0) ∧
      (∀ φ : Place, ∃ w : F, ∀ i, φ (a i) ≠ w) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := h.fits _ (onto 3 1)
    refine ⟨⟨ρ 3 1 b,by simpa only [one_mul,map_add] using hb⟩,fun φ => ?_⟩
    obtain ⟨c,hc⟩ := h.fits _ (onto_place φ)
    refine ⟨-φ c, fun i he => hc i ?_⟩
    rw [one_mul,map_add,he,add_neg_cancel]
  · rintro ⟨⟨β,hβ⟩,h19⟩
    apply admissible_of_local
    intro M hm
    let : Field (R ⧸ M) := Ideal.Quotient.field M
    let φ := Ideal.Quotient.mk M
    have hf : Fits φ 1 a := by
      by_contra hbad
      obtain ⟨inst,hq⟩ := small_quotient_of_failure φ Ideal.Quotient.mk_surjective hbad
      rcases residue_dichotomy φ with ⟨ψ,hψ⟩ | hfull
      · obtain ⟨b,hb⟩ := onto 3 1 β
        apply hbad
        refine ⟨b,fun i hi => hβ i (ψ.injective ?_)⟩
        rw [hψ,RingHom.comp_apply,one_mul,map_add,hb] at hi
        rw [map_zero]
        exact hi
      · have hn := ((primitive 3 1).isUnit (pos 3 1).ne').map φ
        have hd := orderOf_dvd_of_pow_eq_one
          (FiniteField.pow_card_sub_one_eq_one (φ (ξ 3 1)) hn.ne_zero)
        rw [hfull] at hd
        have he := only_nineteen Fintype.one_lt_card (FiniteField.isPrimePow_card _) hd (hq.trans hs)
        let e := (ZMod.ringEquivOfPrime (R ⧸ M) (by decide : Nat.Prime 19) he).symm
        let ψ := e.toRingHom.comp φ
        obtain ⟨w,hw⟩ := h19 ψ
        obtain ⟨b,hb⟩ := onto_place ψ (-w)
        apply hbad
        refine ⟨b,fun i hi => hw i ?_⟩
        have h0 : ψ (b + 1 * a i) = 0 := by
          rw [show ψ = e.toRingHom.comp φ from rfl, RingHom.comp_apply,hi,map_zero]
        rw [one_mul,map_add,hb,neg_add_eq_zero] at h0
        exact h0.symm
    obtain ⟨b,hb⟩ := hf
    exact ⟨b,fun i hi => hb i (Ideal.Quotient.eq_zero_iff_mem.mpr hi)⟩

def α : R := ξ 3 1 + ξ 3 1 ^ 8

theorem cubic : α^3 - 3*α + 1 = 0 := by
  let x := ξ 3 1
  have hr := AdjoinRoot.isRoot_root (cyclotomic (3^(1+1)) ℤ)
  rw [map_cyclotomic,cyclotomic_prime_pow_eq_geom_sum (R := R) Nat.prime_three] at hr
  have he : x^6+x^3+1 = 0 := by
    rw [IsRoot] at hr
    simp only [eval_pow,eval_X,eval_add,eval_zero,sum_range_succ,sum_range_zero] at hr
    change 0 + (x^3)^0 + (x^3)^1 + (x^3)^2 = 0 at hr
    linear_combination hr
  change (x+x^8)^3 - 3*(x+x^8) + 1 = 0
  linear_combination (x^18-x^15+3*x^11+x^9-3*x^8-x^6+3*x^4-3*x+1) * he

def exceptional : Fin 3 → R := ![0,1,α]

theorem exceptional_units : UnitClique exceptional := by
  have h := triangle_units (t := -α) (by linear_combination -cubic)
  simpa only [exceptional,triangle, neg_neg] using h

theorem image_exceptional (φ : Place) (i : Fin 3) : φ (exceptional i) = tri (φ α) i := by
  fin_cases i <;> simp [exceptional,tri]

theorem image_cubic (φ : Place) : φ α ^ 3 - 3 * φ α + 1 = 0 := by
  simpa only [map_pow,map_add,map_mul,map_sub,map_ofNat,map_one,map_zero] using congrArg φ cubic

#print axioms two_place_criterion
#print axioms exceptional_units
end
end YYTbit.PrimePower.Nine
