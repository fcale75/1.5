import ACSP.InertSystem
import ACSP.DiagonalLayer

/-!
# The full principal characters on one classical form

The same form has zero residual traces at the inert places,
nontrivial norm-one action at every auxiliary place and split
regular character on the full principal layer there.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision Picard
open scoped Matrix
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ U V : Subgroup A} {e : T →* A}
    {S : Q → Finset A} {frob : Q → G}

structure AtLevel (e : T →* A) (U : Subgroup A) (v : OddPlace T k Δ) (m : ℕ)
    (j : GL (Fin 2) v.P →* A) where
  matrices : PrincipalMatrices e U v m
  realize : ∀ (h : GL (Fin 2) v.P) X, h.val = entry (v.depth m) X → matrices.p X = j h

variable {W Z : Submodule k (T → k)} {j : K →* T} {R L : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]

theorem Prescribed.full_system [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    (hz : Prescribed j Δ R v m W Z z) (H : TraceBasis k Γ U S frob)
    (lev : Level e ν Γ U V Δ L) (period : L ≤ periods z) (op : IsOpen (U : Set A))
    (inc : ∀ l, GL (Fin 2) (v l).P →* A)
    (layer : ∀ l, AtLevel e U (v l) (m l) (inc l))
    (lam : H.I → Principal v m → order H.K)
    (joint : H.Joint (fun h => e h.element) lam)
    (t : J) (good : Set Q) (D : ∀ q, Local k T (P q))
    (places : ∀ q ∈ good, Good e Δ Γ U S q (D q))
    (spec : ∀ q ∈ good, EvenSpectrum (D q).i (D q).ψ (D q).d.O z)
    (apart : ∀ q ∈ good, ∀ d ∈ S q, ∀ g, Commute d (e ((v t).i g))) :
    ∃ i : H.I, Finite (H.residual i).range ∧
      (∀ q ∈ good, (H.residual i (frob q)).val.trace = 0) ∧
      (∀ l, Nonempty (FullCharacter (H.B i) (v l) (m l) (inc l) H.σ)) ∧
      (∀ l, ∃ X g, (v l).Level (m l) X g ∧
        ClassSet.translate H.K Γ U (e ((v l).i g)) (H.B i) ≠ H.B i) := by
  have norm (h : Principal v m) : e h.element ∈ Subgroup.normalizer (U : Set A) := by
    unfold Principal.element
    rw [← (layer h.j).matrices.onSL h.X h.g h.lev]
    exact (layer h.j).matrices.norm _
  obtain ⟨i,fi,traces,params,moved⟩ :=
    hz.system H lev period op norm lam joint t good D places spec apart
  refine ⟨i,fi,traces,?_,moved⟩
  intro l
  obtain ⟨M,reg,red⟩ := params l
  apply (layer l).matrices.full (layer l).realize (H.B.ne_zero i) reg
  intro X g hg
  let h : Principal v m := ⟨l,X,g,hg⟩
  exact ⟨lam i h,joint i h,red X g hg⟩

end
end ACSP.Balls
