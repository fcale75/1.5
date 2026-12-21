import ACSP.ParityAttachment
import ACSP.ParityQuadraticNorm

/-! # The norm component forces trivial principal action and supplies the Hecke traces -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)

open LocalGroups
variable (lam : Balls.Principal (chosen J d reg) m → order (PadicAlgCl 2))
    (joint : ∀ h, ClassSet.translate (PadicAlgCl 2) J.points.diagonal.range
      (withScalars J.points.scalar Y.level.toSubgroup) (shift J d reg m h) f = (lam h).val • f)


include hd norm lev joint in
theorem attach_norm (abelian : QuadraticInput C) (t : A)
    (ev : eigen J d S Y f a hr un) (nc : ¬ cuspidal J Y f) :
    attached J d S C M Y reg m σ f a := by
  unfold cuspidal OrthogonalToNorms at nc
  push Not at nc
  obtain ⟨fin,g,nz⟩ := nc
  obtain ⟨χ,hχ⟩ := g.property
  have sub : Y.level.toSubgroup ≤ V₀ := le_sup_right
  have sq := squareFactors_range B J.points.diagonal
  obtain ⟨η,lc,rec⟩ := abelian.artin χ
    (hχ.square_trivial sq (scalar_square J) nz Y.level_compact) hχ.locally_constant
    (hχ.positive J.points rfl hd norm)
  let Z := integralModel (characterPair η abelian.cyclotomic)
    (pair_continuous _ _ lc abelian.continuous)
  refine ⟨Z.τ,Z.cont,?_,?_⟩
  · intro q
    let p := primeAt J d S Y hr un q
    let Q := Norms.operator Y.level_compact p
    have atq := rec p.val (fun _ => hχ.unramified (Norms.good_units p))
      (P.norms.ν Q.element) ⟨Norms.away_operator Y.level_compact p,Norms.norm_operator Y.level_compact p⟩
    have value := hχ.same_eigen sub sq nz Q (representatives J d S Y hr un q) (ev q)
    change a q = (Z.τ (C.frob p.val)).val.trace.val
    rw [Z.trace,pair_trace,abelian.good p.val p.property.odd,atq,value]
    unfold Q
    rw [Norms.degree,Nat.cast_add,Nat.cast_one]
  · intro moved
    obtain ⟨X,u,l,ne⟩ := moved t
    let b : Balls.Principal (chosen J d reg) m := ⟨t,X,u,l⟩
    let mat := fun j : A => (principal_matrices J d Y reg m lev j).some
    exact (ne (hχ.fixed_translation sub sq nz Y.level_compact (b.normalizes mat)
      (MonoidHom.mem_ker.mp b.element.property) (joint b))).elim

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic
