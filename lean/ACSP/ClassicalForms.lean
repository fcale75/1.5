import ACSP.OpenLevel
import ACSP.ComparisonAtTwo

/-!
# Classical inputs independently of the product being extended

Q ranges over the good places outside the level. Every statement
about a classical form is made on the full class set before any
particular vector in characteristic two is selected.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision Picard Filter TwoLines
open scoped Matrix
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A}
    {frob : Q → G} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {Y : J → Type} [∀ l, Group (Y l)]
variable {W Z : Submodule k (T → k)} {j : K →* T} {supp : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {t : J}
    {D : ∀ q, Local k T (P q)} {good : Set Q} {R : Subgroup G}
    {loc : ∀ l, Y l →* G} {wild : ∀ l, Subgroup (Y l)}



variable {s : N →* A} {V : Subgroup A} {M : (G →* GL (Fin 2) k) → Prop}

structure Forms (e : T →* A) (s : N →* A) (Γ : Subgroup A) (Δ : Subgroup T)
    (V : Subgroup A) (v : J → OddPlace T k Δ) (t : J) (m : J → ℕ)
    (frob : Q → G) (D : ∀ q, Local k T (P q))
    (R : Subgroup G) (loc : ∀ l, Y l →* G) (wild : ∀ l, Subgroup (Y l))
    (M : (G →* GL (Fin 2) k) → Prop) where
  S : Q → Finset A
  H : TraceBasis k Γ (withScalars s V) S frob
  closed : IsAlgClosed H.K
  inc : ∀ l, GL (Fin 2) (v l).P →* A
  principal : ∀ l, PrincipalAt e s V (v l) (m l) (inc l)
  lam : H.I → Principal v m → order H.K
  joint : H.Joint (fun h => e h.element) lam
  places : ∀ q, Good e Δ Γ (withScalars s V) S q (D q)
  apart : ∀ q, ∀ d ∈ S q, ∀ g, Commute d (e ((v t).i g))
  galois : ∀ i, (∀ l, ∃ X g, (v l).Level (m l) X g ∧
      ClassSet.translate H.K Γ (withScalars s V) (e ((v l).i g)) (H.B i) ≠ H.B i) →
    R ≤ (H.residual i).ker ∧ (∀ g, H.σ (H.ρ i g).val.det = 1) ∧
      (∀ l, Nonempty (LocalTransfer (v l) (H.B i) (inc l) H.σ
        (H.residual i) (loc l) (wild l))) ∧
      (Absolute (H.residual i) → ComparisonAtTwo H.σ (H.ρ i) M)

omit [IsTopologicalGroup A] in
theorem Forms.classical [CharP k 2] (F : Forms e s Γ Δ V v t m frob D R loc wild M)
    (central : s.range ≤ Subgroup.center A)
    (units : ∀ l x, (v l).red x ≠ 0 → IsUnit x)
    (zero : ∀ l, (v l).red ⟨_,(v l).int⟩ = 0) (odd : ∀ l, (2:(v l).F) ≠ 0)
    (op : IsOpen (withScalars s V : Set A))
    (lev : Level e ν Γ (withScalars s V) (withScalars s V) Δ ((withScalars s V).comap e))
    (period : (withScalars s V).comap e ≤ periods z) (good : Set Q) :
    ∃ L : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild, L.Comparison M := by
  let L : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild := {
    U := withScalars s V
    V := withScalars s V
    L := (withScalars s V).comap e
    lev := lev
    period := period
    op := op
    S := F.S
    H := F.H
    closed := F.closed
    inc := F.inc
    layer := fun l => Classical.choice ((F.principal l).layer central (units l) (zero l) (odd l))
    lam := F.lam
    joint := F.joint
    places := fun q _ => F.places q
    apart := fun q _ => F.apart q
    galois := fun i h => ⟨(F.galois i h).1,(F.galois i h).2.1,(F.galois i h).2.2.1⟩ }
  exact ⟨L,fun i h abs => ((F.galois i h).2.2.2 abs).residual⟩

end
end ACSP.Balls
