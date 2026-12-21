import ACSP.ComplexGalois
import ACSP.ComplexHeckeChoice
import ACSP.LocalSurvival
import ACSP.SimultaneousSpherical

/-! # One complex eigenform for all spherical Hecke eigenvalues -/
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
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
/-- The usual unnormalized Hecke eigenvalue equation at one finite level. -/
def levelEigen (N : Norms (F := F) L) (p : Pl) (cp : IsCompact (U : Set L.H))
    (f : L.H → ℂ) (a : N.primes U p p → ℂ) : Prop :=
  ∀ q y, (∑ g ∈ (Norms.operator cp q).S, f (y*g)) = a q * f y

variable {W : Submodule ℂ (L.H → ℂ)}

theorem eigen_at_level (X : Submodule ℂ (L.H → ℂ)) (h : ComplexConstituent Γ X)
    (fin : ∀ U : OpenSubgroup L.H, Finite (Classes Γ U.toSubgroup)) :
    ∃ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)) (f : L.H → ℂ),
      f ∈ X ∧ f ≠ 0 ∧ (∀ g ∈ U, ∀ y, f (y*g) = f y) ∧
      (∀ v, (∃ z ∈ X, z ≠ 0 ∧ sphericalFunction L v z) → L.Full U v) ∧
      ∀ (N : Norms (F := F) L) (p : Pl), ∃ a, levelEigen N p cp f a := by
  let π := Shear.restrict (regular L.H ℂ) X h.stable
  let M : Occurrence Γ π := ⟨X,h.stable,h.left,h.smooth,LinearMap.id,
    Function.surjective_id,fun _ _ => rfl⟩
  have : Nontrivial X := by
    by_contra! hs
    exact h.infinite (by infer_instance)
  have sm := M.smooth_target
  have ad := M.admissible fin
  have irr := restrict_simple h.stable h.simple
  obtain ⟨U,cp,x,nx,hx,full⟩ := simultaneous_level sm irr
  refine ⟨U,cp,x.val,x.property,fun e => nx (Subtype.ext e),
    fun g hg => congrFun (congrArg Subtype.val (hx g hg)),?_,?_⟩
  · rintro v ⟨z,hz,nz,fix⟩
    exact (full v).mpr ⟨⟨z,hz⟩,fun e => nz (congrArg Subtype.val e),
      fun g hg => Subtype.ext (funext (fix g hg))⟩
  intro N p
  have eigen (q : N.primes U p p) :
      ∃ t : ℂ, ∑ g ∈ (Norms.operator cp q).S, π g x = t • x := by
    obtain ⟨T⟩ := Norms.borel_at_good sm ad irr cp q ⟨x,hx,nx⟩
    exact ⟨_,Norms.trace_at_good cp q T irr hx⟩
  choose t ht using eigen
  refine ⟨t,fun q y => ?_⟩
  have z := congrFun (congrArg X.subtype (ht q)) y
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at z
  exact z

open Arithmetic SplitCoordinates IsLocalRing
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z) {e : K₂ ≃+* ℂ}
    {ρ : Galois F →* GL (Fin 2) K₂} {v : HeightOneSpectrum (𝓞 F)}

theorem complex_from_level (odd : AwayFromTwo v) (ne : v ≠ p)
    (cp : IsCompact (U : Set L.H)) {f : L.H → ℂ} (mem : f ∈ W) (nz : f ≠ 0)
    (fix : ∀ g ∈ U, ∀ y, f (y*g) = f y)
    (full : (∃ z ∈ W, z ≠ 0 ∧ sphericalFunction L v z) → L.Full U v)
    {a : Z.norms.primes U p p → ℂ} (eig : levelEigen Z.norms p cp f a)
    {χ : 𝔸ᶠ[F]ˣ →* ℂˣ} (scalar : ∀ u y, f (y*J.points.scalar u) = (χ u).val * f y)
    (good : ∀ q : Z.norms.primes U p p,
      (quadraticReciprocity F).inertia q.val ≤ ρ.ker ∧ e (ρ ((quadraticReciprocity F).frob q.val)).val.trace = a q ∧
      e (ρ ((quadraticReciprocity F).frob q.val)).val.det = (q.val.asIdeal.absNorm : ℂ) *
        (χ (Z.norms.ν (Norms.operator cp q).element)).val) :
    ComplexHecke Z.norms e W ρ v := by
  apply (ComplexHecke.iff_one J odd e W ρ).mpr
  intro std sp
  let q : Z.norms.primes U p p := ⟨v,std,odd,ne,ne,full sp⟩
  obtain ⟨ur,tr,det⟩ := good q
  let π := (Standard.exists_uniformizer v (F := F)).choose
  have hπ := (Standard.exists_uniformizer v (F := F)).choose_spec
  let O := v.adicCompletionIntegers F
  choose b hb using (residue_surjective (R := O))
  obtain ⟨y,ny⟩ := Function.ne_iff.mp nz
  refine ⟨ur,std.some,π,hπ,b,hb,f,mem,(fun g hg => fix _ ((full sp).incl g hg)),y,ny,?_,?_⟩
  · have int : π.val ∈ O.toSubring := by
      change Valued.v π.val ≤ 1
      rw [hπ,← WithZero.exp_zero (M := ℤ),WithZero.exp_le_exp]
      decide
    let i := Norms.embedGL (N := Z.norms) std.some
    have level (g) : i g ∈ U.toSubgroup ↔ integralGL O.toSubring g := by
      rw [← std.some.integral]
      refine ⟨fun h => ?_,fun h => (full sp).incl _ h⟩
      have m : (L.factor v).proj ((L.factor v).incl (std.some.chart g)) ∈ L.K v :=
        (full sp).proj _ h
      rwa [(L.factor v).left] at m
    have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
    let _ := Fintype.ofFinite (ResidueField O)
    have reps (u : U.toSubgroup) : ∃ g,
        (L.factor v).incl ((L.factor v).proj u.val) = i g := by
      obtain ⟨g,hg⟩ := std.some.chart.surjective ((L.factor v).proj u.val)
      exact ⟨g,congrArg (L.factor v).incl hg.symm⟩
    have hx : f ∈ fixedSpace (regular L.H ℂ) U.toSubgroup := fun g hg => funext (fix g hg)
    have t := congrFun (line_sum (O := O.toSubring) (Norms.operator cp q) (residue O)
      int (Norms.uniformizer_residue v π hπ) i level rfl reps b hb hx) y
    simp only [Finset.sum_apply] at t
    rw [finsum_eq_sum_of_fintype,show e (ρ ((quadraticReciprocity F).frob v)).val.trace = a q from tr,← eig q y]
    exact t.symm
  have t := scalar (Z.norms.ν (Norms.operator cp q).element) y
  rw [J.hecke_scalar cp q] at t
  exact (congrArg (· * f y) det).trans ((mul_assoc _ _ _).trans (congrArg (_ * ·) t.symm))

end
end ACSP.LocalGroups
