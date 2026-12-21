import ACSP.ComplexInduction

/-! # Reading arithmetic Frobenius on one spherical local subrepresentation

The local space need only embed in the restriction of the global space.
Evaluate the two local operator identities at a point where the image of
the spherical vector is nonzero. -/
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



open Arithmetic WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det


variable {W : Submodule ℂ (L.H → ℂ)} {e : K₂ ≃+* ℂ} {ρ : Galois F →* GL (Fin 2) K₂}

/-- A single choice of splitting, local embedding and uniformizer suffices. -/
def SphericalFrobenius (N : Norms (F := F) L) (e : K₂ ≃+* ℂ) (W : Submodule ℂ (L.H → ℂ))
    (ρ : Galois F →* GL (Fin 2) K₂) (v : Pl) : Prop :=
  Nonempty (Standard L v (N.n v)) → (∃ f ∈ W, f ≠ 0 ∧ sphericalFunction L v f) →
  (R).inertia v ≤ ρ.ker ∧
  ∃ (M : Standard L v (N.n v)) (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (τ : L.G v →* Y ≃ₗ[ℂ] Y), (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) ∧
    (∃ x ∈ fixedSpace τ (L.K v).toSubgroup, x ≠ 0) ∧
    (∃ i : Y →ₗ[ℂ] W, Function.Injective i ∧
      ∀ g x y, (i (τ g x)).val y = (i x).val (y * (L.factor v).incl g)) ∧
    ∃ (s : ℂˣ) (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ),
      s.val ^ 2 = (v.asIdeal.absNorm : ℂ) ∧ ComplexInduction (N := N) M τ s χ ξ ∧
      ∃ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) ∧
        (ρ ((R).frob v)).val.charpoly.map e.toRingHom =
          (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
          (Polynomial.X - Polynomial.C (s.val * (ξ a).val))

variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

set_option maxHeartbeats 2300000 in
include J in
theorem SphericalFrobenius.hecke (odd : AwayFromTwo v)
    (matchAt : SphericalFrobenius Z.norms e W ρ v) : ComplexHecke Z.norms e W ρ v := by
  apply (ComplexHecke.iff_one J odd e W ρ).mpr
  intro std fixed
  obtain ⟨ur,M,Y,add,modY,τ,ir,⟨x,hx,nx⟩,⟨i,inj,act⟩,s,χ,ξ,sq,ind,π,hπ,pol⟩ :=
    matchAt std fixed
  have : Nontrivial Y := ⟨x,0,nx⟩
  obtain ⟨T,hα,hβ⟩ := ComplexInduction.roots (N := Z.norms) M ind sq π hπ
  rw [Matrix.charpoly_fin_two,← hα,← hβ] at pol
  let A := (ρ ((R).frob v)).val
  have z := congrArg (Polynomial.eval (0 : ℂ)) pol
  have o := congrArg (Polynomial.eval (1 : ℂ)) pol
  simp at z o
  have tr : e A.trace = (v.asIdeal.absNorm : ℂ) * (T.α π).val + (T.β π).val := by
    dsimp only [A]
    linear_combination z - o
  have det : e A.det = (v.asIdeal.absNorm : ℂ) * ((T.α π).val * (T.β π).val) := by
    rw [← mul_assoc]
    exact z
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (κ)
  choose b hb using fun u : (κ) => residue_surjective u
  have nf : (i x).val ≠ 0 :=
    fun h => nx (inj ((Subtype.ext h : i x = 0).trans (map_zero i).symm))
  obtain ⟨y,ny⟩ := Function.ne_iff.mp nf
  refine ⟨ur,M,π,hπ,b,hb,_,(i x).property,?_,y,ny,?_,?_⟩
  · intro g hg u
    rw [← act,hx g hg]
  · rw [finsum_eq_sum_of_fintype]
    let l := (LinearMap.proj y).comp (W.subtype.comp i)
    have h := congrArg l (M.local_trace π hπ b hb T ir hx)
    rw [map_sum,map_smul,smul_eq_mul,← tr] at h
    simp only [l,LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply,act] at h
    exact h
  · have central (g : L.G v) : Commute (M.chart (GeneralLinearGroup.scalar (Fin 2) π)) g := by
      obtain ⟨w,rfl⟩ := M.chart.surjective g
      exact (central_scalar π w).map M.chart
    have h := scalar_formula M.chart.toMonoidHom T ir π central x
    change e A.det * _ = _ * (i x).val (y * (L.factor v).incl
      (M.chart.toMonoidHom (GeneralLinearGroup.scalar (Fin 2) π)))
    rw [det,← act,h,map_smul]
    exact mul_assoc _ _ _

end
end ACSP.LocalGroups
