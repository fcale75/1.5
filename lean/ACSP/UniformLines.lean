import ACSP.LinesAtDepth
import ACSP.UniformProducts

/-!
# From the paired spaces to the two lines

The quadratic extension and the places separating it from the
other possibilities are fixed before choosing any depths.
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


theorem uniform_lines [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    {ε : TwoLines.Quadratic G} {C : Counting Q} {θ : T ≃* T} {f : ℕ} {S : Set Q}
    (prime : ∀ l, (Fintype.card (v l).F).Prime)
    (ch : C.Chebotarev frob) (sep : Separates ε R loc) (t : J)
    (many : C.Positive (Pairs D θ f W Z ∩ S))
    (apart : ∀ᶠ q in cofinite, ∀ s ∈ supp, ∀ g, Commute ((D q).i g) s)
    (make : ∀ m : J → ℕ, ∃ z, Prescribed j Δ supp v m W Z z) :
    ∃ (z₀ : (J → ℕ) → T → k) (good : Set Q) (d : ℕ),
      (∀ m, Prescribed j Δ supp v m W Z (z₀ m)) ∧ good ⊆ S ∧ C.Positive good ∧
      ∀ m : J → ℕ, d ≤ m t →
        ∀ F : ClassicalLevel e ν Γ Δ v t m (z₀ m) frob D good R loc wild,
          Nonempty (LinesAt F ε) := by
  obtain ⟨z₀,prod,pos⟩ := uniform_products many apart make
  obtain ⟨d,hd⟩ := lines_at_depth (e := e) (ν := ν) (Γ := Γ) (wild := wild)
    (D := D) prime pos ch sep t z₀ prod (fun _ h => h.2)
  exact ⟨z₀,_,d,prod,fun _ h => h.1,pos,hd⟩

end
end ACSP.Balls
