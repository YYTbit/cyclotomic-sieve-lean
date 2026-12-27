-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import SharpNine

@[expose] public section
open Finset
namespace YYTbit.PrimePower.Nine
noncomputable section
abbrev F := ZMod 19
abbrev H := ZMod 457
local instance prime19' : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance prime457 : Fact (Nat.Prime 457) := ⟨by norm_num⟩

/-- The three positions after reduction at an unramified place of size nineteen. -/
def tri (t : F) : Fin 3 → F := ![0,1,t]

theorem cubic_certificate (t : F) (ht : t^3-3*t+1 = 0) :
    ∃ y : H, y ≠ 1 ∧ y^19 = 1 ∧ 1+y+y^t.val = 0 := by
  have hor : t = 3 ∨ t = 7 ∨ t = 9 := by
    exact (by decide +kernel : ∀ a : F, a^3-3*a+1 = 0 → a = 3 ∨ a = 7 ∨ a = 9) t ht
  rcases hor with rfl | rfl | rfl
  · exact ⟨16,by decide +kernel⟩
  · exact ⟨215,by decide +kernel⟩
  · exact ⟨256,by decide +kernel⟩

def wave (y : H) (x : F) : H := y^x.val

theorem wave_add {y : H} (hy : y^19 = 1) (a b : F) :
    wave y (a+b) = wave y a * wave y b := by
  unfold wave
  rw [ZMod.val_add,← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 19,pow_add,pow_mul,hy,one_pow,mul_one]

theorem wave_sum {y : H} (hne : y ≠ 1) (hy : y^19 = 1) :
    ∑ a : F, wave y a = 0 := by
  have h : (∑ a : F, wave y a) * y = ∑ a : F, wave y a := by
    calc
      _ = ∑ a : F, wave y (a+1) := by
        rw [sum_mul]
        exact sum_congr rfl (fun a _ => by
          rw [wave_add hy,show wave y 1 = y by unfold wave; rw [show (1:F).val=1 by decide,pow_one]])
      _ = _ := Equiv.sum_comp (Equiv.addRight (1:F)) (wave y)
  exact (mul_eq_zero.mp (show (∑ a : F, wave y a)*(y-1) = 0 by
    rw [mul_sub, mul_one,h,sub_self])).resolve_right (sub_ne_zero.mpr hne)

theorem wave_pair {y : H} (hy : y^19 = 1) (a b : F) :
    wave y a + wave y b ≠ 0 := by
  have hu (c : F) : (wave y c)^19 = 1 := by
    unfold wave
    rw [← pow_mul, mul_comm, pow_mul, hy,one_pow]
  intro he
  have h := hu a
  rw [eq_neg_of_add_eq_zero_left he,Odd.neg_pow (by decide : Odd 19),hu] at h
  exact (by decide : (-1:H) ≠ 1) h

/-- A surjection with two excess entries cannot have zero sum for this character. -/
theorem excess_two {D : Type*} [Fintype D] (hD : Fintype.card D = 21) (f : D → F)
    (hf : Function.Surjective f) {y : H} (hne : y ≠ 1) (hy : y^19 = 1) :
    ∑ d : D, wave y (f d) ≠ 0 := by
  classical
  let g : F → D := Function.surjInv hf
  have hr : Function.RightInverse g f := Function.rightInverse_surjInv hf
  let S := univ.image g
  have hs : S.card = 19 := by
    unfold S
    rw [card_image_of_injective _ hr.injective, card_univ,ZMod.card]
  have he : Sᶜ.card = 2 := by rw [card_compl,hD,hs]
  obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp he
  have hm : ∑ d ∈ S, wave y (f d) = 0 := by
    unfold S
    rw [sum_image hr.injective.injOn]
    simpa only [show ∀ i, f (g i) = i from hr] using wave_sum hne hy
  rw [← sum_add_sum_compl S,hm,zero_add,hab',sum_pair hab]
  exact wave_pair hy _ _

/-- Seven arbitrary translates of this triple never cover the field. -/
theorem no_seven_cover {t : F} (ht : t^3-3*t+1 = 0) (v : Fin 7 → F) :
    ¬ Function.Surjective (fun e : Fin 7 × Fin 3 => v e.1 + tri t e.2) := by
  intro hf
  obtain ⟨y,hne,hy,htri⟩ := cubic_certificate t ht
  apply excess_two (by simp) _ hf hne hy
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  simp only [wave_add hy,← mul_sum]
  have h0 : ∑ i : Fin 3, wave y (tri t i) = 0 := by
    rw [Fin.sum_univ_three]
    change wave y 0 + wave y 1 + wave y t = 0
    simpa only [wave, show (0:F).val = 0 by decide,show (1:F).val = 1 by decide,pow_zero,pow_one]
      using htri
  rw [h0,mul_zero]

#print axioms no_seven_cover
end
end YYTbit.PrimePower.Nine
