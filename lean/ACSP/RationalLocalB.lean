import ACSP.OddRamifiedB
import ACSP.LocalSymplecticBound
import ACSP.CentralExtensionClass

/-! # Theorem B over the rationals from a central extension

The hypotheses after inverting one place are unchanged. For the full
adelic group we use a rational lift and one central element in the
closure of the commutator subgroup. The order of the extension kernel
and the order of the metaplectic kernel are not assumed.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (hd : B.definite) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition


open FiniteIdeles
local notation "C" => arithmeticPrimes F

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 2200000 in
theorem rational_local (nh : ¬ Hamilton F D)
    (higher : ∀ v, HigherRankAt ((T).diagonal u) v)
    (higherPlane : ∀ v, HigherRankAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
    (p : E →* (N).H) [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (j : (B.hermitian (sig.diagonal m)).group →* E) (lift : ∀ r, p (j r) = (T).diagonal u r)
    (ct : Continuous p) (op : IsOpenMap p) (sur : Function.Surjective p)
    (V : OpenSubgroup E) (cv : IsCompact (V : Set E))
    (x : p.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have := FiniteIsometries.second B (sig.diagonal m) U cp
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (U.isOpen.mem_nhds U.one_mem)
  have nonzero := nonzero_of_extension cen j lift ct op sur V cv x ne der
  have size := FiniteIsometries.metaplectic_order B (sig.diagonal m) higher
    (Sp.RankOne.symplectic_bound _) nonzero
  exact rational_frobenius sig hd dim nh higher higherPlane forms surfaces size U cp

end
end ACSP.Arithmetic
