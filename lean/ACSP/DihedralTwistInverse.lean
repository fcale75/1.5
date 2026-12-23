import ACSP.DihedralTwistPolar

/-! # Inverting the matrix of the relative polarization -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {m : ℕ} (p : (Fin 3 ⊕ Fin m) → (X ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) => E) X p))
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (R : PicardSystem E.left A) (Q : PicardSystem X.left C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open Hermitian.Form.UnitPair
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)

include prod in
omit [GrpObj X] [∀ i, IsMonHom (p i)] in
theorem block_inverse (f : X ⟶ X)
    (hf : ∀ i : J, f ≫ p i = if z₀ = i then p x₀ * (p z₀)⁻¹ else p (swap m i)) :
    IsIso f := by
  let u (i : J) := if x₀ = i then p z₀ * p x₀ else p (swap m i)
  let g := Fan.IsLimit.lift prod u
  have hg (i : J) : g ≫ p i = if x₀ = i then p z₀ * p x₀ else p (swap m i) :=
    Fan.IsLimit.fac prod _ i
  refine ⟨g,?_,?_⟩
  · apply Fan.IsLimit.hom_ext prod
    intro i
    change (f ≫ g) ≫ p i = 𝟙 X ≫ p i
    rcases i with i|i
    · fin_cases i <;> simp [Category.assoc,hg,hf,swap,Equiv.swap_apply_def,comp_mul]
    simp [Category.assoc,hg,hf,swap,Equiv.swap_apply_def]
  apply Fan.IsLimit.hom_ext prod
  intro i
  change (g ≫ f) ≫ p i = 𝟙 X ≫ p i
  rcases i with i|i
  · fin_cases i <;> simp [Category.assoc,hf,hg,swap,Equiv.swap_apply_def,comp_mul,GrpObj.comp_inv]
  simp [Category.assoc,hf,hg,swap,Equiv.swap_apply_def]

end
end ACSP.Arithmetic.Dihedral
