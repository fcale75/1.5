import ACSP.LocalTransfer

/-!
# Inputs on one definite class set

All the data in this structure may vary with the depths. In
particular there is no uniformity requirement on the coefficient
field, on the basis of forms, or on the finite quotient of the
Galois group. The conditions on ramification and compatibility are
only needed on forms with nontrivial norm-one action.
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

structure ClassicalLevel (e : T →* A) (ν : A →* N) (Γ : Subgroup A) (Δ : Subgroup T)
    (v : J → OddPlace T k Δ) (t : J) (m : J → ℕ) (z : T → k)
    (frob : Q → G) (D : ∀ q, Local k T (P q)) (good : Set Q)
    (R : Subgroup G) (loc : ∀ l, Y l →* G) (wild : ∀ l, Subgroup (Y l)) where
  U : Subgroup A
  V : Subgroup A
  L : Subgroup T
  lev : Level e ν Γ U V Δ L
  period : L ≤ periods z
  op : IsOpen (U : Set A)
  S : Q → Finset A
  H : TraceBasis k Γ U S frob
  closed : IsAlgClosed H.K
  inc : ∀ l, GL (Fin 2) (v l).P →* A
  layer : ∀ l, AtLevel e U (v l) (m l) (inc l)
  lam : H.I → Principal v m → order H.K
  joint : H.Joint (fun h => e h.element) lam
  places : ∀ q ∈ good, Good e Δ Γ U S q (D q)
  apart : ∀ q ∈ good, ∀ d ∈ S q, ∀ g, Commute d (e ((v t).i g))
  galois : ∀ i, (∀ l, ∃ X g, (v l).Level (m l) X g ∧
      ClassSet.translate H.K Γ U (e ((v l).i g)) (H.B i) ≠ H.B i) →
    R ≤ (H.residual i).ker ∧ (∀ g, H.σ (H.ρ i g).val.det = 1) ∧
      ∀ l, Nonempty (LocalTransfer (v l) (H.B i) (inc l) H.σ
        (H.residual i) (loc l) (wild l))

variable {W Z : Submodule k (T → k)} {j : K →* T} {supp : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {t : J}
    {D : ∀ q, Local k T (P q)} {good : Set Q} {R : Subgroup G}
    {loc : ∀ l, Y l →* G} {wild : ∀ l, Subgroup (Y l)}

theorem ClassicalLevel.choose [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    (F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild)
    (prime : ∀ l, (Fintype.card (v l).F).Prime)
    (hz : Prescribed j Δ supp v m W Z z)
    (spec : ∀ q ∈ good, EvenSpectrum (D q).i (D q).ψ (D q).d.O z) :
    ∃ i : F.H.I, Finite (F.H.residual i).range ∧
      (∀ q ∈ good, (F.H.residual i (frob q)).val.trace = 0) ∧
      (∀ l, ∃ X g, (v l).Level (m l) X g ∧
        ClassSet.translate F.H.K Γ F.U (e ((v l).i g)) (F.H.B i) ≠ F.H.B i) ∧
      R ≤ (F.H.residual i).ker ∧ (∀ g, (F.H.residual i g).val.det = 1) ∧
      ∃ p : ∀ l, TwoLines.LocalPair (F.H.residual i) (loc l),
        ∀ l, (p l).w ∈ wild l ∧ (p l).size = (Fintype.card (v l).F)^(2*m l+1) := by
  obtain ⟨i,fi,tr,chars,moved⟩ := hz.full_system F.H F.lev F.period F.op F.inc F.layer
    F.lam F.joint t good D F.places spec F.apart
  obtain ⟨unram,det,comp⟩ := F.galois i moved
  have pair (l : J) : ∃ p : TwoLines.LocalPair (F.H.residual i) (loc l),
      p.w ∈ wild l ∧ p.size = (Fintype.card (v l).F)^(2*m l+1) := by
    obtain ⟨c⟩ := chars l
    let _ := F.closed
    obtain ⟨L⟩ := comp l
    obtain ⟨A₀⟩ := L.comparison (prime l) (F.layer l) c
    exact A₀.pair (prime l)
  choose p hp using pair
  exact ⟨i,fi,tr,moved,unram,fun g => (F.H.residual_det i g).trans (det g),p,hp⟩

end
end ACSP.Balls

