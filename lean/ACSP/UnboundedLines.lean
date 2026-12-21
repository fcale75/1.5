import ACSP.UniformLines

/-!
# Residual representations with arbitrarily large inertia image

The condition M is imposed only on the actual residual representation
of a lift with nontrivial local action and absolutely irreducible
reduction. Both comparisons at two will use this statement.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {k G W : Type} [Field k] [Group G] [Group W] [TopologicalSpace G]

structure Large (ε : Quadratic G) (R : Subgroup G) (j : W →* G)
    (I : Subgroup W) (ρ : G →* GL (Fin 2) k) (d : ℕ) where
  lc : IsLocallyConstant ρ
  finite : Finite ρ.range
  det : ∀ g, (ρ g).val.det = 1
  unram : R ≤ ρ.ker
  p : LocalPair ρ j
  wild : p.w ∈ I
  bound : d ≤ p.size
  B : GL (Fin 2) k
  sign : Sign (basisChange ρ B) ε
  diag : (basisChange ρ B (j p.w)).val =
    diagonal ![(p.α p.w).val, (p.β p.w).val]

def Unbounded (ε : Quadratic G) (R : Subgroup G) (j : W →* G) (I : Subgroup W)
    (M : (G →* GL (Fin 2) k) → Prop) : Prop :=
  ∀ d : ℕ, ∃ ρ, M ρ ∧ Nonempty (Large ε R j I ρ d)

end
end ACSP.TwoLines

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


def ClassicalLevel.Comparison (F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild)
    (M : (G →* GL (Fin 2) k) → Prop) : Prop :=
  ∀ i, (∀ l, ∃ X g, (v l).Level (m l) X g ∧
    ClassSet.translate F.H.K Γ F.U (e ((v l).i g)) (F.H.B i) ≠ F.H.B i) →
    Absolute (F.H.residual i) → M (F.H.residual i)

variable {ε : TwoLines.Quadratic G} {M : (G →* GL (Fin 2) k) → Prop}

omit [IsTopologicalGroup A] in
theorem LinesAt.large [CharP k 2] [CompactSpace G]
    {F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild}
    (L : LinesAt F ε) (comp : F.Comparison M)
    (prime : (Fintype.card (v t).F).Prime) {d : ℕ} (hd : d ≤ m t) :
    M (F.H.residual L.i) ∧
      Nonempty (TwoLines.Large ε R (loc t) (wild t) (F.H.residual L.i) d) := by
  refine ⟨comp L.i L.moved L.irreducible,⟨⟨F.H.residual_lc L.i,F.H.residual_finite L.i,
    L.det,L.unram,L.p t,(L.size t).1,?_,L.B,L.sign,L.diag⟩⟩⟩
  rw [(L.size t).2]
  exact le_trans (show d ≤ 2*m t+1 by omega) (Nat.lt_pow_self prime.one_lt).le

theorem unbounded [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    {C : Counting Q} {θ : T ≃* T} {f : ℕ} {S : Set Q}
    (prime : ∀ l, (Fintype.card (v l).F).Prime)
    (ch : C.Chebotarev frob) (sep : Separates ε R loc) (t : J)
    (many : C.Positive (Pairs D θ f W Z ∩ S))
    (apart : ∀ᶠ q in cofinite, ∀ s ∈ supp, ∀ g, Commute ((D q).i g) s)
    (make : ∀ m : J → ℕ, ∃ z, Prescribed j Δ supp v m W Z z)
    (levels : ∀ good ⊆ S, C.Positive good → ∀ m z, Prescribed j Δ supp v m W Z z →
      ∃ F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild, F.Comparison M) :
    TwoLines.Unbounded ε R (loc t) (wild t) M := by
  obtain ⟨z,good,b,prod,sub,pos,lines⟩ := uniform_lines (e := e) (ν := ν)
    (Γ := Γ) (wild := wild) prime ch sep t many apart make
  intro d
  let n := fun _ : J => max b d
  obtain ⟨F,comp⟩ := levels good sub pos n _ (prod n)
  obtain ⟨L⟩ := lines n (le_max_left b d) F
  exact ⟨_,L.large comp (prime t) (le_max_right b d)⟩

end
end ACSP.Balls
