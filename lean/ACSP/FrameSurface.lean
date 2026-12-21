import ACSP.AwaySurface
import ACSP.UniformSurface

/-!
# A comparison independent of all symplectic bases

The input refers only to a rational frame and an extension of
each embedding of the ground field. Use the unmodified column
matrices at t. The adelic group of special isometries away from t
is the closure of the rational group with those factors omitted.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open Detection Sp
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [Field k]
    {t : ℕ} [Fact t.Prime] {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

structure FrameSurface (k : Type) [Field k] (d : specialGroup z →* A)
    (σ : I → E →+* ℚ_[t]) where
  T : Type
  [groupT : Group T]
  [topT : TopologicalSpace T]
  [contT : IsTopologicalGroup T]
  [tdT : TotallyDisconnectedSpace T]
  [sepT : T2Space T]
  δ : GU (frameForm z).val →* T
  embed : A →* T
  closed : IsClosedEmbedding embed
  away : ∀ y, embed (d y) = δ (frameGU z y)
  K : OpenSubgroup T
  integral : IntegralAway t δ K.toSubgroup
  compact : IsCompact (K : Set T)
  spectral : ∀ U : OpenSubgroup T, U ≤ K →
    Nonempty (Cosets.SpectralInput δ (atSplit σ (fun _ => 1)) U.toSubgroup k)

variable {A₀ : Type} [Group A₀] [TopologicalSpace A₀]
    {d : specialGroup z →* A} {w : Factor (Split ℚ_[t] I) A}
    {d₀ : specialGroup z →* A₀} {σ : I → QuadraticAlgebra F Q.a 0 →+* ℚ_[t]}

set_option maxHeartbeats 1400000 in
theorem FrameSurface.in_bases (S : FrameSurface z k d₀ σ) (cov : Covers σ)
    (i : I) (C : I → GL (Fin 3) ℚ_[t])
    (at_t : ∀ y, atSplit σ C (frameInclusion z y) = specialAt t I (w.proj (d y)))
    (j : w.proj.ker →* A₀) (hj : IsClosedEmbedding j)
    (comm : ∀ y, j (w.remainder (d y)) = d₀ y) : Nonempty (AwaySurface z k d w) := by
  obtain @⟨T,_,_,_,_,_,δ,e,cl,away,K,integ,cp,spec⟩ := S
  let a : GroupAt ℚ_[t] I := (1,C)
  have eq (x : Pairs E) :
      atSplit σ C x = MulAut.conj a (atSplit σ (fun _ => 1) x) := by
    refine Prod.ext (by simp [atSplit,a,MulAut.conj_apply]) (funext fun l => ?_)
    change MulAut.conj (C l) _ =
      C l * (MulAut.conj (1 : GL (Fin 3) ℚ_[t]) (GeneralLinearGroup.map (σ l) x.2)) * (C l)⁻¹
    simp
  refine ⟨{
    σ := σ, C := C, at_t := at_t, T := T, δ := δ,
    embed := e.comp j, closed := cl.comp hj,
    away := fun y => (congrArg e (comm y)).trans (away y),
    K := K, integral := integ, covers := cov, compact := cp, spectral := ?_ }⟩
  intro U le
  obtain ⟨s⟩ := spec U le
  refine Cosets.spectral_conjugate s (Cosets.free_split _ _ _ _ i) a ?_
  intro x
  rw [eq,MulAut.conj_apply,inv_mul_cancel_right]

end
end ACSP.Picard.Sim
