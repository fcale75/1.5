import ACSP.ResidualSatakeScheme

/-! # Using the attachment at an odd auxiliary prime for the split case above two -/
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


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


local notation "Rec" => QuadraticForms.quadraticReciprocity F

open GLTwo


variable (ι : PadicAlgCl 2 ≃+* ℂ)

open LocalGroups Weil
variable {X : Type} [AddCommGroup X] [Module K₂ X] {τ : L.H →* X ≃ₗ[K₂] X}
    (M : ClassSet.Realization J.points.diagonal.range τ ι) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (inf : ¬ FiniteDimensional K₂ X)
    {π : Galois F →* GL (Fin 2) K₂}


set_option maxHeartbeats 3200000 in
theorem FiniteAtTwo.level (hd : B.definite) (law : B.NormTheorem)
    (aux : SplitAttachment J d ι)
    (above : FiniteAtTwo J U σ ι)
    (fin : E.Finite) (hr : r ∈ E) (sub : A ⊆ E) (one : ∀ q : A, degreeOne q.val) (t : A)
    (ur : Y.U r = U.U) (un : regularOff J d Y E) :
    AtLevel J d S Y reg σ a ι hr un (OneResidualModel (integralGalois r) ((Rec).decomposition r) σ) := by
  intro X _ _ _ τ sm ad ir inf real x nx fix eig _
  obtain ⟨M⟩ := real
  have sc (u) : τ (J.points.scalar u) x = x :=
    fix _ (show J.points.scalar u ∈ J.points.scalar.range ⊔ Y.level.toSubgroup from
      (le_sup_left : J.points.scalar.range ≤ J.points.scalar.range ⊔ Y.level.toSubgroup)
        ⟨u,rfl⟩)
  have fx : x ∈ fixedSpace τ Y.level.toSubgroup :=
    fun g hg => fix g ((le_sup_right : Y.level.toSubgroup ≤ J.points.scalar.range ⊔
      Y.level.toSubgroup) hg)
  have center := trivial_scalars J ir nx sc
  have loc (g) (hg : g ∈ U.U) : τ ((L.factor r).incl g) x = x :=
    fx _ ((Y.incl_mem g).mpr (ur.symm ▸ hg))
  obtain ⟨T,nt,δ,sn,adm,irr,_,factor⟩ :=
    (secondGL (reg t).2.some d J).toPlace.exists_factor τ sm ad ir nx
  obtain ⟨π,sat,_⟩ := aux t.val (reg t) τ inf M sm ad ir δ sn adm irr factor
  have two (irr : ∀ N : Hecke.IntegralModel π, Absolute (N.modRep σ)) :
      OneResidualModel (integralGalois r) ((Rec).decomposition r) σ π := by
    let N := Hecke.integralModel π sat.1
    obtain ⟨ξ,tr,⟨model⟩⟩ := above τ sm ad ir inf M center ⟨x,nx,loc⟩
      ⟨_,ResidualSatake.integral J σ ι M ir inf sat N,irr N⟩
    exact ⟨ξ,tr.1,ResidualSatake.agrees J σ ι M ir inf hd law sat tr,model.model⟩
  have ht : t.val ∈ E := sub t.property
  have fac := SeriesTraces.factors J d reg ι M ir inf hd law one sat
    (aux.series J d ι τ sm ad ir inf M center)
  have ops := fun q : P.norms.primes Y.level t.val t.val =>
    SatakeAttachment.scalar_level J M sm ad ir inf hd law sat Y.level_compact q nx fx sc
  have off (v : Pl) (out : v ∉ E) :
      (Rec).inertia v ≤ π.ker ∧ (π ((Rec).frob v)).val.det = (v.asIdeal.absNorm : K₂) := by
    let q : away Set.univ E := ⟨⟨v,Set.mem_univ _⟩,out⟩
    have op := ops (primeAt J d Set.univ Y ht un q)
    exact ⟨op.1,op.2.2⟩
  refine ⟨π,sat.1,?_,?_,fun v out => (off v out).1,fac,two⟩
  · intro q
    exact smul_left_injective K₂ nx ((eig q).symm.trans
      (ops (primeAt J d S Y ht un q)).2.1)
  filter_upwards [fin.compl_mem_cofinite] with v hv
  exact (off v hv).2


theorem FiniteAtTwo.residual (hd : B.definite) (law : B.NormTheorem)
    (cof : S ∈ cofinite) (ns : ¬ B.divisionAt r)
    (aux : SplitAttachment J d ι)
    (above : FiniteAtTwo J U σ ι) : SplitResidualInput J d S U σ := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig
  exact AtLevel.attach J d S Y reg m σ x a ι hd law cof fin nz cusp eig
    (fun dv => (ns dv).elim) (FiniteAtTwo.level J d S U Y reg σ a ι hd law aux above
      fin hr sub one t ur un)

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
