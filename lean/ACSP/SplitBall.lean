import ACSP.SplitNormTest
import ACSP.Unary

/-!
# An eigenfunction of the test character cannot be a unary ball

At the first place use the two norm signs to force the good
neighbors to be invariant. At the second use the difference on
two cosets of the kernel. Only cuspidal traces are needed. No translation of the characteristic-zero
class set at the second place is required.
-/
namespace ACSP.ClassSet
open Module Hecke OddDivision DoubleCoset Generation
noncomputable section
variable {k A G T Y N : Type} [Field k] [Group A] [Group G] [Group T]
    [AddCommGroup Y] [Module k Y] [Group N] [TopologicalSpace N]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {j : N → T}

structure SplitInput (k : Type) [Field k] (e : T →* A) (i : G →* T)
    (j : N → T) (u : T) (Γ U : Subgroup A) (ε : A → Bool) where
  finite : Finite (Classes Γ U)
  Q : Type
  S : Q → Finset A
  reps : ∀ q, Representatives U (S q)
  away : ∀ q, ∀ d ∈ S q, d*e u = e u*d
  awayP : ∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  P : GaloisFamily K I Q
  sign : ∀ q, ∀ d ∈ S q, ε d = P.sign q
  B : Basis I K (Classes Γ U → K)
  eigen : EigenModNorm e P S (Γ := Γ) (U := U) B
  depth : ∀ l, P.Scalar l → ∀ t : T,
    comparison Γ U (fun x => e (t*j x)) (e u) K (B l) ∈ differences N K

attribute [instance] SplitInput.field SplitInput.ultra SplitInput.zero

variable [IsTopologicalGroup N] [CompactSpace N] [TotallyDisconnectedSpace N]
    [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace T]
    {P : Type} [Field P] [TopologicalSpace P] [CharP k 2]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    {θ : Bool → G ≃* G} {H : Subgroup G} {Δ : Subgroup T}
    {ω : G →* Y ≃ₗ[k] Y} {φ : Y}

theorem split_ball (pair : Marks.Pair P (twists ω θ))
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε) (conj : Conjugations e U i H ε θ)
    (op : IsOpen (U : Set A)) (C : SplitInput k e i j u Γ U ε)
    (orders : ∀ L : OpenNormalSubgroup N, (Nat.card (N ⧸ L.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (gen : Cyclic ω φ) (ball : ∀ h ∈ H, ω h φ = φ)
    (f : Y →ₗ[k] T → k) (eqv : ∀ g y t, f (ω g y) t = f y (t*i g))
    {x : A → k} (ex : Extends e Γ U (f φ) x) (c : k) (t : T)
    (same : ∀ z, f φ (t*j z*u) - f φ (t*j z) = c) : c = 0 := by
  classical
  have _ := C.finite
  have _ := Module.Finite.finite_basis C.B
  let _ := Fintype.ofFinite C.I
  obtain ⟨v,rfl⟩ := lift C.σ C.surj x (fun _ h _ h' => ex.invariant h h')
  have marks := marked sgn conj gen ball f eqv ex
  have localFix := compared_mod_norm pair ap.normal sgn C.S C.P.sign C.awayP C.sign _
    marks (C.eigen.paired C.σ C.reps C.B v)
  apply C.eigen.split_test C.σ C.reps C.B ap.normal (fun z => e (t*j z)) u
    orders (fun l h => C.depth l h t) C.away v (fun q => fixed_away ap ex op _ (localFix q) u)
  intro z
  rw [← map_mul,ex.restrict,ex.restrict,same]

end
end ACSP.ClassSet
