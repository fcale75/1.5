import ACSP.DihedralPairBasis
import ACSP.DihedralSubspaceKernel
import ACSP.ReindexPlaces

/-! # A single binary subgroup suffices for all positive subspaces -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel
attribute [local instance] Kernel.conjugation
noncomputable section
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V] {B : QuaternionModel F D}
    {H : Form D V} {σ : F →+* ℝ} {u : V} {a : F} (sig : Signature H σ u a)
    (norm : B.NormTheorem) {m : ℕ} (dim : 3 + m = finrank D V)

abbrev binaryWeights (sig : Signature H σ u a) (m : ℕ) :=
  (sig.diagonal m ∘ binaryIndices m) ∘ Sum.inl

def binaryEmbedding :
    (B.hermitian (binaryWeights sig m)).group →* H.group :=
  (sig.coordinates norm dim).toMonoidHom.comp
    ((B.reindex (sig.diagonal m) (binaryIndices m)).symm.toMonoidHom.comp
      (B.block (sig.diagonal m ∘ binaryIndices m)))

theorem binary_coordinates :
    ∃ f : ((Fin 2 ⊕ Fin (m+1)) → D) ≃ₗ[D] V,
      (∀ x y, H.h (f x) (f y) = (B.hermitian (sig.diagonal m ∘ binaryIndices m)).h x y) ∧
      ∀ g x, (binaryEmbedding sig norm dim g).val (f x) =
        f ((B.block (sig.diagonal m ∘ binaryIndices m) g).val x) := by
  obtain ⟨h,_,iso,act⟩ := sig.coordinates_spec norm dim
  let r := binaryIndices m
  refine ⟨(LinearEquiv.funCongrLeft D D r).symm.trans h,?_,?_⟩
  · intro x y
    change H.h (h (x ∘ r.symm)) (h (y ∘ r.symm)) = _
    rw [iso,← B.reindex_pair (sig.diagonal m) r]
    simp only [Function.comp_def,Equiv.symm_apply_apply,r]
  intro g x
  let b := B.block (sig.diagonal m ∘ binaryIndices m) g
  change (sig.coordinates norm dim ((B.reindex (sig.diagonal m) r).symm b)).val
    (h (x ∘ r.symm)) = h (b.val x ∘ r.symm)
  rw [act]
  change h (b.val ((x ∘ r.symm) ∘ r) ∘ r.symm) = _
  simp only [Function.comp_def,Equiv.symm_apply_apply]

set_option maxHeartbeats 700000 in
theorem conjugate_binary (defi : B.definite) {L : Submodule D V} (h : RationalSpace H σ L) :
    ∃ c : H.group, ∀ g ∈ (binaryEmbedding sig norm dim).range, c*g*c⁻¹ ∈ fixingSpace H L := by
  obtain ⟨x,y,hx,hy,s,yx,yy⟩ := perpendicular_pair B sig norm defi h
  obtain ⟨f,fx,fy,iso⟩ := pair_basis s yx yy norm dim
  obtain ⟨w,wiso,act⟩ := binary_coordinates sig norm dim
  let c : H.group := ⟨w.symm.trans f,by
    intro z t
    change H.h (f (w.symm z)) (f (w.symm t)) = _
    rw [iso,← wiso,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]⟩
  refine ⟨c,?_⟩
  rintro _ ⟨g,rfl⟩ z hz
  let d := sig.diagonal m ∘ binaryIndices m
  have zero : f.symm z ∘ Sum.inl = 0 := by
    funext i
    have perp : H.h (f (Pi.basisFun D _ (.inl i))) z = 0 := by
      fin_cases i
      · exact fx.symm ▸ hx z hz
      · exact fy.symm ▸ hy z hz
    have t := iso (f.symm z) (Pi.basisFun D _ (.inl i))
    rw [LinearEquiv.apply_symm_apply,H.symm,perp,star_zero,pair_axis] at t
    exact (mul_eq_zero.mp t.symm).resolve_right ((d (.inl i)).isUnit.map (algebraMap F D)).ne_zero
  have fix : (B.block d g).val (f.symm z) = f.symm z := by
    funext i
    cases i with
    | inl i =>
      change g.val (f.symm z ∘ Sum.inl) i = (f.symm z ∘ Sum.inl) i
      rw [zero,map_zero]
    | inr i => rfl
  change f (w.symm ((binaryEmbedding sig norm dim g).val (w (f.symm z)))) = z
  rw [act,LinearEquiv.symm_apply_apply,fix,LinearEquiv.apply_symm_apply]

end
end ACSP.Arithmetic.Dihedral
