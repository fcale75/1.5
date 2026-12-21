import ACSP.ParityInput
import ACSP.CommonRank

/-!
# A common rank bound gives the nonconstant function

Use the same stable subspace at every place. Only the domain of
the restriction map changes when we pass to this subspace. The
perpendicular representation and its fixed-vector test are unchanged.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology OddDivision Detection ClassSet Balls Jacobi
noncomputable section

variable {k G V H T J : Type} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H] [Group T] [TopologicalSpace T]
    [CharP k 2] [IsAlgClosed k]
    {ρ : G →* V ≃ₗ[k] V} {res : V →ₗ[k] H} {τ : T →* G} {Δ : Subgroup T}
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, CompleteSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {C : Counting J} {M : Submodule k V} {t u : T}

theorem family_ball (many : C.Positive Set.univ) (D : ∀ r, Local k T (P r))
    (E : ∀ r, Factor (GroupSp (Fin 3) (P r)) G) (ei : ∀ r, Continuous (E r).incl)
    (σ : ∀ r, GroupSp (Fin 2) (P r) →* H ≃ₗ[k] H)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x)) (cont : Continuous τ)
    (rat : ∀ δ ∈ Δ, ∀ x, res (ρ (τ δ) x) = res x)
    (fixed : ∀ r x, (∀ g, ρ ((E r).incl g) x = x) → x = 0)
    (axis : ∀ r g, (E r).incl ((D r).a g) = τ ((D r).i g))
    (comm : ∀ r y g, Commute (τ y) ((E r).incl (extendPair 2 (P r) g)))
    (eq : ∀ r g y, res (ρ ((E r).incl (extendPair 2 (P r) g)) y) = σ r g (res y))
    (perp : ∀ r x, (∀ g, σ r g x = x) → x = 0)
    (sph : ∀ x, ∀ᶠ r in cofinite, AxisFixed (D r).d.O (D r).a (ρ.comp (E r).incl) x)
    (stable : ∀ g x, x ∈ M → ρ g x ∈ M) (x : M)
    (ne : restriction (ρ.comp τ) res x.val t ≠ restriction (ρ.comp τ) res x.val u)
    (fin : (Set.range (restriction (ρ.comp τ) res x.val)).Finite)
    (rank : ∀ r y X, X.IsSymm →
      freq (D r).d.add ((Shear.restrict ρ M stable).comp (E r).incl) X y → X.rank ≤ 1) :
    HasBall C D Δ := by
  let μ := Shear.restrict ρ M stable
  have integral : ∀ᶠ r in cofinite, AxisFixed (D r).d.O (D r).a (μ.comp (E r).incl) x := by
    filter_upwards [sph x.val] with r h
    exact ⟨fun b hb => Subtype.ext (h.1 b hb),Subtype.ext h.2.1,Subtype.ext h.2.2⟩
  obtain ⟨b,lc,inv,var,_,hit⟩ := positive_ball (x := x) (t := t) (u := u)
    (τ := μ.comp τ) (res := res.comp M.subtype) (Δ := Δ) C many D
    (fun r => μ.comp (E r).incl) σ
    (fun r => smooth_restriction stable _ (fun y => (sm y).comp_continuous (ei r)))
    (fun r => fixed_restriction stable _ (fixed r)) rank
    (fun r g => congrArg μ (axis r g).symm) (fun r y g => (comm r y g).map μ)
    (fun r g y => eq r g y.val) perp
    (smooth_restriction stable τ (fun y => (sm y).comp_continuous cont))
    (fun δ h y => rat δ h y.val) ne fin integral
  exact ⟨b,⟨lc,inv⟩,var,hit⟩

end
end ACSP.Sp.Line
