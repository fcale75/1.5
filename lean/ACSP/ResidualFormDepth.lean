import ACSP.HeckeDepthTransfer
import ACSP.ResidualUpperBreak

/-! # Comparing the depth of a quaternionic eigenform with residual ramification

The good factors belong to an ordinary characteristic-zero attachment.
The comparison at the division place only concerns the last positive
break of a residual representation with the same good polynomials. -/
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


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)



open LocalInertia
variable {k : Type} [Field k] [CharP k 2]

def ResidualDepthAtLevel (P : Points B N) (e : K₂ ≃+* ℂ)
    (π : order (PadicAlgCl 2) →+* k) : Prop :=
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
      ∀ d : ℚ, 0 < d → IsLeast (formDepthSet (r := r) C f) d →
        ∃ σ : Galois F →* GL (Fin 2) k, IsLocallyConstant σ ∧ ReductionAtPrimes π ρ σ ∧
          UpperBreak (σ.comp ((R).decomposition r.v)) d

variable {P : Points B N} {e : K₂ ≃+* ℂ} {π : order (PadicAlgCl 2) →+* k}

theorem ResidualDepthAtLevel.oneLevel [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) (odd : (2 : 𝓞 F) ∉ r.v.asIdeal)
    (forms : ResidualDepthAtLevel (r := r) C P e π) : OneLevelGalois P r e := by
  intro U cp fin f nf fix W c full χ sm fc rat sc moved a eigen
  obtain ⟨ρ,ct,good,localData⟩ := forms U cp fin f nf fix c full χ sm fc rat sc moved a eigen
  refine ⟨ρ,ct,good,fun tame => False.elim ?_⟩
  obtain ⟨x,hx,_,y,move⟩ := moved
  obtain ⟨n,pos,depth⟩ := form_positive_depth (r := r) C norm c
    (generator (regular L.H ℂ) f).property nf hx move
  obtain ⟨σ,lc,red,br⟩ := localData _ (by positivity) depth
  obtain ⟨g,hg,ne⟩ := ((red.break_iff ct lc odd).mpr br).nontrivial
  exact ne (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))

end
end ACSP.LocalGroups
