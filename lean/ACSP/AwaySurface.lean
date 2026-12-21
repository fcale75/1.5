import ACSP.FrameSimilitude

/-!
# Assembling the adelic map from the part away from t

At t it suffices to identify the matrices of rational elements
in the specified bases. Away from t the inclusion into the
similitudes is independent of the basis at t.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open Detection Sp
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Field k]
    {t : ℕ} [Fact t.Prime] {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

variable {d : specialGroup z →* A} {w : Factor (Split ℚ_[t] I) A}

structure AwaySurface (k : Type) [Field k] (d : specialGroup z →* A)
    (w : Factor (Split ℚ_[t] I) A) where
  σ : I → E →+* ℚ_[t]
  C : I → GL (Fin 3) ℚ_[t]
  at_t : ∀ y, atSplit σ C (frameInclusion z y) = specialAt t I (w.proj (d y))
  T : Type
  [groupT : Group T]
  [topT : TopologicalSpace T]
  [contT : IsTopologicalGroup T]
  [tdT : TotallyDisconnectedSpace T]
  [sepT : T2Space T]
  δ : GU (frameForm z).val →* T
  embed : w.proj.ker →* T
  closed : IsClosedEmbedding embed
  away : ∀ y, embed (w.remainder (d y)) = δ (frameGU z y)
  K : OpenSubgroup T
  integral : IntegralAway t δ K.toSubgroup
  covers : Covers σ
  compact : IsCompact (K : Set T)
  spectral : ∀ U : OpenSubgroup T, U ≤ K →
    Nonempty (Cosets.SpectralInput δ (atSplit σ C) U.toSubgroup k)

set_option maxHeartbeats 600000 in
theorem AwaySurface.assemble (D₀ : AwaySurface z k d w)
    (inc : Continuous w.incl) (pr : Continuous w.proj) :
    Nonempty (AdelicSurface z k d w.incl 0 (fun _ => 1)) := by
  obtain @⟨σ,C,at_t,T,_,_,_,_,_,δ,e,cl,away,K,integ,cov,cp,spec⟩ := D₀
  let sq : Square d (frameInclusion z) δ (atSplit σ C) := {
    j := w.combine e (specialAt t I)
    closed := w.closed_combine inc pr cl special_closed
    incl := frame_mem z
    comm := fun y => Prod.ext (away y) (at_t y).symm }
  have split : sq.SplitAt w.incl (fun _ => 1) := by
    constructor
    · intro g
      rw [← special_split]
      exact w.combine_incl e (specialAt t I) g
    intro a ha
    exact w.combine_kernel (j := specialAt t I) cl.injective a ha
  exact ⟨{
    H := frameForm z, gram := frameForm_gram z, σ := σ, C := C, T := T, δ := δ,
    square := sq, split := split, K := K, integral := integ, covers := cov, compact := cp,
    spectral := spec }⟩

end
end ACSP.Picard.Sim
