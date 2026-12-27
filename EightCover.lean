-- SPDX-License-Identifier: Apache-2.0
-- Yingtao Yang (杨颖涛), School of Computer Science and Engineering, Sun Yat-sen University.
-- Prepared with GPT-6 in Codex.
module

public import SevenCover

@[expose] public section
open Finset
namespace YYTbit.PrimePower.Nine
open YYTbit.ResidueBarrier
noncomputable section
local instance primeN19b : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Covering certificates indexed by the normalized third point. -/
def offsets8 (t : F) : Fin 8 → F :=
  if t = 2 ∨ t = 4 ∨ t = 9 ∨ t = 11 ∨ t = 16 ∨ t = 18 then ![0,3,5,8,10,12,15,17]
  else if t = 7 ∨ t = 10 ∨ t = 13 then ![0,2,5,8,10,13,16,18]
  else if t = 5 ∨ t = 15 then ![0,3,6,9,12,15,16,18]
  else if t = 6 ∨ t = 14 then ![0,4,7,8,11,15,16,18]
  else if t = 3 ∨ t = 17 then ![0,4,5,9,10,14,15,18]
  else if t = 8 then ![0,3,4,9,13,15,17,18]
  else ![0,2,4,8,13,14,17,18]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem table8 :
    ∀ t : F, t ≠ 0 → t ≠ 1 → ∀ w : F, ∃ j : Fin 8, ∃ i : Fin 3,
      tri t i + offsets8 t j = w := by
  decide +kernel

theorem all_triples (a : Fin 3 → F) (hi : Function.Injective a) :
    ∃ d : Fin 8 → F, ∀ w : F, ∃ j : Fin 8, ∃ i : Fin 3, a i + d j = w := by
  let m := a 1 - a 0
  have hm : m ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
  let t := (a 2 - a 0) / m
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hi.ne (by decide))) hm
  have ht1 : t ≠ 1 := by
    intro h
    have he := (div_eq_one_iff_eq hm).mp h
    exact hi.ne (by decide : (2:Fin 3) ≠ 1) (by unfold m at he; linear_combination he)
  have ha (i : Fin 3) : a i = m * tri t i + a 0 := by
    fin_cases i
    · simp [tri]
    · simp [tri,m]
    · change a 2 = m * t + a 0
      rw [show m*t=a 2-a 0 by unfold t; field_simp]
      ring
  refine ⟨fun j => m * offsets8 t j, fun w => ?_⟩
  obtain ⟨j,i,he⟩ := table8 t ht ht1 ((w-a 0)/m)
  refine ⟨j,i,?_⟩
  rw [ha i]
  rw [eq_div_iff hm] at he
  linear_combination he

/-- No fixed exceptional triple survives all eight common-slope rows, even when
both the common slope and all the row shifts vanish at the ramified place. -/
theorem eight_obstructs (a : Fin 3 → R) (ha : UnitClique a) :
    ∃ v : Fin 8 → R, (∀ j, ρ 3 1 (v j) = 0) ∧
      (∃ β : ZMod 3, ∀ e, β + ρ 3 1 (rows (fun _ => 39) v a e) ≠ 0) ∧
      ¬Admissible 1 (rows (fun _ => 39) v a) := by
  obtain ⟨d,hd⟩ := all_triples _ (residues_injective π₁₉ ha)
  let v : Fin 8 → R := fun j => 39 * ((d j).val : R)
  have hv (j) : ρ 3 1 (v j) = 0 := by
    simp only [v,map_mul,map_ofNat,show (39 : ZMod 3) = 0 by decide,zero_mul]
  have hv' (j) : π₁₉ (v j) = d j := by
    simp only [v,map_mul,map_ofNat,show (39 : F) = 1 by decide,one_mul,map_natCast,ZMod.natCast_zmod_val]
  refine ⟨v,hv,⟨1,?_⟩,?_⟩
  · intro e
    simp only [rows,map_add,map_mul,map_ofNat,hv,show (39 : ZMod 3) = 0 by decide,zero_mul,add_zero]
    decide
  · intro h
    obtain ⟨b,hb⟩ := h.fits _ pi_onto
    obtain ⟨j,i,he⟩ := hd (-π₁₉ b)
    apply hb (j,i)
    simp only [one_mul,rows,map_add,map_mul,map_ofNat,hv',show (39 : F) = 1 by decide,he,add_neg_cancel]

#print axioms eight_obstructs
end
end YYTbit.PrimePower.Nine
