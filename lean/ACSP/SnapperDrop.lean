import ACSP.SnapperCommonAffine

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem generic_family {Z : Scheme.{0}} [NoetherianSpace Z] (s : Set Z) (hs : IsClosed s) :
    ∃ (I : Type) (_ : Finite I) (y : I → Z), (∀ i, y i ∈ s) ∧ ∀ x ∈ s, ∃ i, x ≤ y i := by
  have : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite (irreducibleComponents s) := NoetherianSpace.finite_irreducibleComponents
  refine ⟨irreducibleComponents s,this,fun i => (genericPoints.ofComponent i).val.val,
    fun i => (genericPoints.ofComponent i).val.property,?_⟩
  intro x hx
  let z : s := ⟨x,hx⟩
  let i : irreducibleComponents s := ⟨_,irreducibleComponent_mem_irreducibleComponents z⟩
  have h : (genericPoints.ofComponent i).val ⤳ z := by
    rw [specializes_iff_mem_closure,genericPoints.isGenericPoint_ofComponent i]
    exact mem_irreducibleComponent
  exact ⟨i,h.map continuous_subtype_val⟩

theorem raise_coheight (U : X.left.Opens) (n : ℕ)
    (h : ∀ x : X.left, x ∉ U → (n : ℕ∞) ≤ coheight x) :
    ∃ V : X.left.Opens, IsAffineOpen V ∧
      ∀ x : X.left, x ∉ V ⊔ U → ((n+1 : ℕ) : ℕ∞) ≤ coheight x := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  obtain ⟨I,fi,y,mem,cov⟩ := generic_family _ U.isOpen.isClosed_compl
  obtain ⟨V,aff,hy⟩ := common_affine_family (X := X) y
  refine ⟨V,aff,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := cov x (fun hu => hx (Or.inr hu))
  have lt : x < y i := ⟨hi,fun le => hx (Or.inl
    ((Scheme.le_iff_specializes.mp le).mem_open V.isOpen (hy i)))⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (h _ (mem i)) _).trans (coheight_add_one_le lt)

end
end ACSP.Polarization.Snapper
