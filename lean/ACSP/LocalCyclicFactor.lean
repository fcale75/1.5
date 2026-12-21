import ACSP.LocalTransfer
import ACSP.ClassSubquotient

/-! # A local irreducible quotient of one global cyclic representation -/
namespace ACSP.ClassSet
open Matrix Picard Weil Balls Topology
noncomputable section
variable {A H K : Type} [Group A] [Group H] [Field K] {Γ U : Subgroup A}
    {f : Classes Γ U → K}
    (Q : SimpleQuotient (regular A K) (pullClass Γ U K f))
    (i : H →* A)
    (L : SimpleQuotient (Q.σ.comp i) (imageVector Q))

theorem translates_map {V : Type} [AddCommGroup V] [Module K V]
    {π : H →* V ≃ₗ[K] V} {x : V} (q : SimpleQuotient π x) :
    ∃ p : V →ₗ[K] (cyclic π x ⧸ q.N),
      ∀ g, p (π g x) = q.σ g (q.N.mkQ (generator π x)) := by
  obtain ⟨p,hp⟩ := q.N.mkQ.exists_extend
  refine ⟨p,fun g => ?_⟩
  rw [q.act]
  exact DFunLike.congr_fun hp ⟨_,Generation.orbit_stable π x g _ (generator π x).property⟩

theorem compose_translates {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {π : H →* V ≃ₗ[K] V} {x : V}
    (q : SimpleQuotient π x) (y : H → W)
    (a : ∃ p : W →ₗ[K] V, ∀ g, p (y g) = π g x) :
    ∃ h : W →ₗ[K] (cyclic π x ⧸ q.N),
      ∀ g, h (y g) = q.σ g (q.N.mkQ (generator π x)) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨u,hu⟩ := translates_map q
  exact ⟨u.comp p,fun g => (congrArg u (hp g)).trans (hu g)⟩

theorem local_relations :
    ∃ h : (A → K) →ₗ[K] (cyclic (Q.σ.comp i) (imageVector Q) ⧸ L.N),
      ∀ g, h (right K (i g) (f ∘ DoubleCoset.mk Γ U)) =
        L.σ g (L.N.mkQ (generator (Q.σ.comp i) (imageVector Q))) := by
  apply compose_translates L (fun g => right K (i g) (f ∘ DoubleCoset.mk Γ U))
  obtain ⟨p,hp⟩ := translates_map Q
  exact ⟨p,fun g => hp (i g)⟩

theorem smooth_local_quotient [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace H] (op : IsOpen (U : Set A)) (ct : Continuous i) :
    Smooth L.σ :=
  L.smooth fun v => ((occurrence Q op).smooth_target v).comp_continuous ct

end
end ACSP.ClassSet
