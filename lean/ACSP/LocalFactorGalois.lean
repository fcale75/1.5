import ACSP.TameHaarCoefficient
import ACSP.CuspidalConductor

/-! # The odd division prime via local factors of one complex constituent -/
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


/-- The dimension appearing in the dual Euler polynomial.
The fixed space is taken before semisimplifying the inertia action. -/
def inertiaDimension (v : Pl) (ρ : Galois F →* GL (Fin 2) K₂) : ℕ :=
  Module.finrank K₂ (LocalInertia.fixedColumns (ρ.comp ((R).decomposition v))
    (LocalInertia.inertia (v.adicCompletion F)))

theorem inertiaDimension_le (v : Pl) (ρ : Galois F →* GL (Fin 2) K₂) :
    inertiaDimension v ρ ≤ 2 := by
  unfold inertiaDimension
  apply le_trans (Submodule.finrank_le _)
  rw [Module.finrank_pi,Fintype.card_fin]

theorem ArtinAt.of_tame {v : Pl} {ρ : Galois F →* GL (Fin 2) K₂} {a : ℕ}
    (art : ArtinAt v ρ a) (tame : (R).wild v ≤ ρ.ker) :
    a = 2 - inertiaDimension v ρ := by
  obtain ⟨s,sw,eq⟩ := art
  have zero : s = 0 := sw.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))
  rw [zero,add_zero] at eq
  exact eq

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

/-- The local input is a functional equation with the Galois conductor
and Euler degree bound, for a single coefficient nonzero at the identity. -/
def LocalFactorGalois (P : Points B N) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    Finite (Classes P.diagonal.range U.toSubgroup) →
    ∀ f : L.H → ℂ, f ≠ 0 → (∀ g ∈ U, ∀ y, f (y*g) = f y) →
    let W := cyclic (regular L.H ℂ) f
    ComplexConstituent P.diagonal.range W →
    (∀ v, (∃ h ∈ W, h ≠ 0 ∧ sphericalFunction L v h) → L.Full U v) →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u y, f (y * P.scalar u) = (χ u).val * f y) →
    (∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧ ∃ y, f (y*r.factor.incl d) ≠ f y) →
    ∀ a, levelEigen N r.v cp f a →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q : N.primes U r.v r.v,
        (R).inertia q.val ≤ ρ.ker ∧ e (ρ ((R).frob q.val)).val.trace = a q ∧
        e (ρ ((R).frob q.val)).val.det = (q.val.asIdeal.absNorm : ℂ) *
          (χ (N.ν (Norms.operator cp q).element)).val) ∧
      ∃ n : ℕ, ArtinAt r.v ρ n ∧ HaarCoefficient (r := r) C W n (inertiaDimension r.v ρ)

theorem LocalFactorGalois.oneLevel [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) {P : Points B N} {e : K₂ ≃+* ℂ}
    (h : LocalFactorGalois (r := r) C P e) : OneLevelGalois P r e := by
  intro U cp fin f nf fix W c full χ sm fc rat sc moved a eigen
  obtain ⟨ρ,ct,good,n,art,coefficient⟩ := h U cp fin f nf fix c full χ sm fc rat sc moved a eigen
  exact ⟨ρ,ct,good,fun tame => coefficient.invariant C norm c (inertiaDimension_le r.v ρ)
    (art.of_tame tame)⟩

end
end ACSP.LocalGroups
