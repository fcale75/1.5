import ACSP.AffinePairVanishing
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Splitting a fraction on the intersection of two principal opens -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace PrimeSpectrum Opposite
noncomputable section
variable {R : CommRingCat.{0}} (M : (Spec R).Modules)
set_option maxHeartbeats 900000

local instance onPrincipal (f : R) : Module R Γ(M,basicOpen f) :=
  inferInstanceAs (Module R ((modulesSpecToSheaf.obj M).obj.obj (op (basicOpen f))))

set_option backward.isDefEq.respectTransparency false
theorem power_divide (f : R) (n : ℕ) (y : Γ(M,basicOpen f)) :
    ∃ a : Γ(M,basicOpen f), f ^ n • a = y := by
  have h := (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) f le_rfl).pow n
  rw [← map_pow] at h
  exact ((Module.End.isUnit_iff _).mp h).surjective y

theorem clear_pair (f g : R) (n : ℕ) (x : Γ(M,basicOpen (f*g))) (y : Γ(M,⊤))
    (eq : (f*g)^n • x = M.presheaf.map (basicOpen (f*g)).leTop.op y) :
    ∃ a : Γ(M,basicOpen f),
      M.presheaf.map (homOfLE (basicOpen_mul_le_left f g)).op a = g^n • x := by
  obtain ⟨a,ha⟩ := power_divide M f n (M.presheaf.map (basicOpen f).leTop.op y)
  refine ⟨a,?_⟩
  apply (Scheme.Modules.isSMulRegular_of_le_basicOpen (M := M) (basicOpen_mul_le_left f g)).pow n
  dsimp only
  erw [← Scheme.Modules.map_smul_Spec (M := M),ha,← M.presheaf.map_comp_apply,← mul_smul,← mul_pow,eq]
  rfl

theorem clear_both (f g : R) (n : ℕ) (x : Γ(M,basicOpen (f*g))) (y : Γ(M,⊤))
    (eq : (f*g)^n • x = M.presheaf.map (basicOpen (f*g)).leTop.op y) :
    ∃ b : Γ(M,basicOpen g),
      M.presheaf.map (homOfLE (basicOpen_mul_le_right f g)).op b = f^n • x := by
  obtain ⟨b,hb⟩ := power_divide M g n (M.presheaf.map (basicOpen g).leTop.op y)
  refine ⟨b,?_⟩
  apply (Scheme.Modules.isSMulRegular_of_le_basicOpen (M := M) (basicOpen_mul_le_right f g)).pow n
  dsimp only
  erw [← Scheme.Modules.map_smul_Spec (M := M),hb,← M.presheaf.map_comp_apply,smul_comm (g^n),
    ← mul_smul,← mul_pow,eq]
  rfl

theorem principal_split [M.IsQuasicoherent] (f g : R) (co : IsCoprime f g)
    (x : Γ(M,basicOpen (f*g))) :
    ∃ (a : Γ(M,basicOpen f)) (b : Γ(M,basicOpen g)),
      M.presheaf.map (homOfLE (basicOpen_mul_le_left f g)).op a -
        M.presheaf.map (homOfLE (basicOpen_mul_le_right f g)).op b = x := by
  have loc := (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let u := ((modulesSpecToSheaf.obj M).obj.map (basicOpen (f*g)).leTop.op).hom
  have : IsLocalizedModule.Away (f*g) u := loc _
  obtain ⟨n,y,e⟩ := IsLocalizedModule.Away.surj u (f*g) x
  obtain ⟨a,ha⟩ := clear_pair M f g n x y e
  obtain ⟨b,hb⟩ := clear_both M f g n x y e
  obtain ⟨r,s,h⟩ := co.pow (m := n) (n := n)
  refine ⟨s • a,-(r • b),?_⟩
  erw [map_neg,sub_neg_eq_add,Scheme.Modules.map_smul_Spec (M := M),Scheme.Modules.map_smul_Spec (M := M),ha,hb]
  change s • (g ^ n • x) + r • (f ^ n • x) = x
  rw [← mul_smul,← mul_smul,← add_smul,add_comm,h,one_smul]

end
end ACSP.Inversion.ProjectivePair.Cech

