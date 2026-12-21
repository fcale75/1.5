import ACSP.NormPairIndices
import ACSP.QuadraticArtin

/-! # The cyclic first inequality for the quadratic reciprocity data -/
namespace ACSP.Arithmetic.FiniteIsometries
open NumberField IsDedekindDomain Hermitian TwoLines FiniteIdeles ACSP.LocalIndex
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] {C : Reciprocity F}
    {r : HeightOneSpectrum (𝓞 F)}

theorem CyclicAt.conjugates {G Y : Type} [Group G] [TopologicalSpace G] [Group Y]
    {ε : Quadratic G} {N : Subgroup G} {d : Y →* G} {p : ℕ}
    {K : Subgroup ε.ker} [K.Normal] (ram : TwoLines.CyclicAt ε N d p K)
    (b : ε.ker) (a h : G) (eq : b.val = a * h * a⁻¹)
    (mem : h ∈ d.range ∨ h ∈ N) : b ∈ K := by
  let x := MulAut.conjNormal a⁻¹ b
  have hx : x.val = h := by
    change a⁻¹ * b.val * (a⁻¹)⁻¹ = h
    rw [eq]
    group
  have hb : MulAut.conjNormal a x = b := by
    apply Subtype.ext
    change a * x.val * a⁻¹ = b.val
    rw [hx,eq]
  rw [← hb]
  exact mem.elim (fun hd => ram.split a x (hx.symm ▸ hd))
    (fun hn => ram.unram a x (hx.symm ▸ hn))

set_option maxHeartbeats 1200000 in
theorem local_norm_at_two (usual : AtOdd.usualInertia C) (two : (2 : 𝓞 F) ∈ r.asIdeal) :
    LocalNormAtTwo C r two := by
  intro ε lc S fin t ht odd split atR E inst prime deg P g hg act f hf pv h hh e ct inv pe cover
    K normal ram L fd gal cyc idx fix
  let _ : NumberField L := NumberField.of_module_finite E L
  apply pair_indices C L P usual (r := r) (S := S) _ _ _ cover
  · intro b a y eq hy
    apply (fix b).mpr
    apply CyclicAt.conjugates ram _ a y _ hy
    exact eq
  · rw [pv]
    exact under_chosen C two f hf
  intro x
  apply Subtype.ext
  exact (act _).trans (g.commutes x)

theorem cyclic_first_at_two (two : (2 : 𝓞 F) ∈ r.asIdeal) :
    CyclicFirstInequality (QuadraticForms.quadraticReciprocity F) r two :=
  CyclicFirstInequality.of_norms (local_norm_at_two (fun _ => rfl) two)

end
end ACSP.Arithmetic.FiniteIsometries
