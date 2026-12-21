import ACSP.ComplexConstituent
import ACSP.LocalHeckeValue

/-! # Classical Hecke values determine the spherical comparison

For each place we may use a different form and a different point of evaluation.
The comparison only uses two values on that form, at a point where it is nonzero.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}




open ClassSet.SplitCoordinates IsLocalRing
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)

def sphericalFunction (L : LocalGroups (HeightOneSpectrum (𝓞 F))) (v : Pl) (f : L.H → ℂ) : Prop :=
  ∀ g ∈ L.K v, ∀ a, f (a * (L.factor v).incl g) = f a

def ComplexHecke (N : Norms (F := F) L) (e : K₂ ≃+* ℂ) (W : Submodule ℂ (L.H → ℂ))
    (ρ : Galois F →* GL (Fin 2) K₂) (v : Pl) : Prop :=
  ∀ M : Standard L v (N.n v), (∃ f ∈ W, f ≠ 0 ∧ sphericalFunction L v f) →
    (R).inertia v ≤ ρ.ker ∧
    ∃ π : (v.adicCompletion F)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) ∧
    ∃ b : ResidueField (v.adicCompletionIntegers F) → v.adicCompletionIntegers F,
      (∀ u, residue (v.adicCompletionIntegers F) (b u) = u) ∧
    ∃ f ∈ W, sphericalFunction L v f ∧ ∃ y, f y ≠ 0 ∧
    let A := (ρ ((R).frob v)).val
    let i := Norms.embedGL (N := N) M
    (∑ᶠ z : Option (ResidueField (v.adicCompletionIntegers F)),
      f (y * i (rep (O := (v.adicCompletionIntegers F).toSubring) b z * dilation π))) =
      e A.trace * f y ∧
    e A.det * f y = (v.asIdeal.absNorm : ℂ) * f (y * i (GeneralLinearGroup.scalar (Fin 2) π))

variable {e : K₂ ≃+* ℂ} (J : Realization Γ σ e)

theorem ComplexHecke.spherical (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) (ne : v ≠ p) (odd : AwayFromTwo v)
    (h : ComplexHecke N e J.space ρ v) : SingleSpherical N σ ρ v := by
  intro std sp
  have test : ∃ f ∈ J.space, f ≠ 0 ∧ sphericalFunction L v f := by
    obtain ⟨x,nx,fix⟩ := sp
    exact ⟨J.forms x,⟨x,rfl⟩,fun h => nx (J.inj (h.trans (map_zero _).symm)),
      fun g hg => J.fixed_iff.mp (fix g hg)⟩
  obtain ⟨ur,π,hπ,b,hb,_,⟨x,rfl⟩,fix,y,ny,tr,det⟩ := h std.some test
  have fx (g) (hg : g ∈ L.K v) : σ ((L.factor v).incl g) x = x :=
    J.fixed_iff.mpr (fix g hg)
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (κ)
  obtain ⟨T,_⟩ := (unique_satake (N := N) sm ad irr ne odd std sp).exists.choose_spec
  obtain ⟨sum,scalar⟩ := Norms.local_values (N := N) std.some T irr sm fx π hπ b hb
  let A := (ρ ((R).frob v)).val
  let i := Norms.embedGL (N := N) std.some
  have t : A.trace = (v.asIdeal.absNorm : K₂) * (T.α π).val + (T.β π).val := by
    apply e.injective
    apply mul_right_cancel₀ ny
    rw [← tr,finsum_eq_sum_of_fintype]
    exact J.value_sum x y (fun z => i (rep (O := (Oᵥ).toSubring) b z * dilation π)) sum
  have d : A.det = (v.asIdeal.absNorm : K₂) * (T.α π).val * (T.β π).val := by
    apply e.injective
    apply mul_right_cancel₀ ny
    rw [det,mul_assoc (v.asIdeal.absNorm : K₂),map_mul,map_natCast,mul_assoc]
    exact congrArg ((v.asIdeal.absNorm : ℂ) * ·) (J.value_one x y _ scalar)
  obtain ⟨s,sq⟩ := spherical_root v
  obtain ⟨Y,nt,τ,_,_,_,factor,_,χ,ξ,ind,poly⟩ :=
    spherical_tensor_polynomial (N := N) sm ad irr ne odd std sp s sq
  refine ⟨ur,std.some,s,sq,Y,inferInstance,inferInstance,nt,τ,factor,χ,ξ,ind,π,hπ,?_⟩
  rw [← poly π hπ,satake_uniformizer sm ad irr ne odd std sp T π hπ]
  change A.charpoly = _
  rw [Matrix.charpoly_fin_two,t,d]
  simp only [map_add,map_mul]
  ring

end
end ACSP.LocalGroups
