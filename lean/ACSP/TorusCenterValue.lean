import ACSP.HeckeCenterAction

/-! # Reading the torus centre on a character

Evaluate its group algebra coefficient at any open subgroup on which
the character is trivial. Naturality identifies the answer with the
action on the line, independently of the subgroup. -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {T k Z : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Field k] [CommRing Z] (C : SmoothCenter T k Z) (χ : T →* kˣ)

def characterLine : T →* k ≃ₗ[k] k where
  toFun a := LinearEquiv.smulOfUnit (χ a)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (χ 1).val * x = x
    rw [map_one,Units.val_one,one_mul]
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    change (χ (a*b)).val * x = (χ a).val * ((χ b).val * x)
    rw [map_mul,Units.val_mul,mul_assoc]

omit [IsTopologicalGroup T] in
theorem characterLine_smooth (lc : IsLocallyConstant χ) : Smooth (characterLine χ) :=
  fun x => lc.comp (fun u => u.val * x)

def torusValue (J : OpenSubgroup T) (z : Z) : k :=
  let c := coefficients J.toSubgroup C J.isOpen z
  ∑ x ∈ c.support, c x * (χ x.out).val

theorem torusValue_eq (lc : IsLocallyConstant χ) (J : OpenSubgroup T)
    (sub : J.toSubgroup ≤ χ.ker) (z : Z) :
    C.act (characterLine χ) (characterLine_smooth χ lc) z 1 = torusValue C χ J z := by
  have fix (g) (hg : g ∈ J.toSubgroup) : characterLine χ g 1 = 1 := by
    change (χ g).val * 1 = 1
    rw [MonoidHom.mem_ker.mp (sub hg),Units.val_one,one_mul]
  rw [finite_formula J.toSubgroup J.isOpen C _ _ z fix (fun x => x.out)
    (fun x => QuotientGroup.out_eq' x)]
  apply Finset.sum_congr rfl
  intro x _
  change _ * ((χ x.out).val * 1) = _ * (χ x.out).val
  rw [mul_one]

theorem torusValue_independent (lc : IsLocallyConstant χ) {J L : OpenSubgroup T}
    (j : J.toSubgroup ≤ χ.ker) (l : L.toSubgroup ≤ χ.ker) (z : Z) :
    torusValue C χ J z = torusValue C χ L z :=
  (torusValue_eq C χ lc J j z).symm.trans (torusValue_eq C χ lc L l z)

end
end ACSP.Picard.CosetInduction
