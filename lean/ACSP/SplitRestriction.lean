import ACSP.TwoPlaceRestriction
import ACSP.PlaneGeometry

/-!
# Detecting a vector while avoiding both selected places

Use the point reflection and its torus as in the odd division case.
The auxiliary split factor at which one tests noncentrality is
disjoint from both factors at which we remove components.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k]

open Kernel Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {G E A B Γ F : Type} [Field F] [Group G] [Group E] [Group A] [Group B] [Group Γ]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] [TopologicalSpace A] [IsTopologicalGroup A]
    {p : E →* G} {q : A →* B} {j : Γ →* E} {φ : A →* E} {η : B →* G}
    {R Q : Type} [Field R] [CharZero R] [NontriviallyNormedField Q] [CompleteSpace Q] [CharZero Q]
    {w : Factor (GroupSp (Fin 3) R) G} {v : Factor (GroupSp (Fin 3) Q) G} {s t : E}

theorem near_of_coordinates (D : Factor (GroupSp (Fin 3) F) G)
    (D' : Factor (GroupSp (Fin 3) P) G)
    (onto : Function.Surjective p) (op : IsOpenMap p)
    (cont : Continuous φ) (square : ∀ a, p (φ a) = η (q a))
    (dense : DenseRange j) (proper : IsProperMap p)
    (ref : SplitReflection p w v s) (coord : SplitTorus p v s t)
    (aw : ∀ g, D.proj (w.incl g) = 1) (bw : ∀ g, D'.proj (w.incl g) = 1)
    (K : Subgroup G) (cp : IsCompact (K : Set G))
    (small : (K : Set G) ∈ 𝓝 1) (projV : Continuous v.part)
    (ontoH : Function.Surjective q) (loc : Factor (GroupSp (Fin 2) Q) B)
    (compat : ∀ b, η (loc.incl (loc.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp loc.incl)) (inside : p t ∈ (η.comp loc.incl).range)
    (axes : ∀ U : OpenSubgroup G, (∀ g, D.proj g = 1 → D'.proj g = 1 → g ∈ U) →
      CoordinatePosition j p φ v s U) :
    Near D D' (adelic k onto (ker_inner p)) (restrictX k cont square) := by
  have : Group.IsPerfect (GroupSp (Fin 2) Q) := Sp.perfect
  intro x nx U supp
  obtain ⟨b,hb,seen⟩ := ref.coordinate coord dense proper op onto K cp U
    (by rintro _ ⟨g,rfl⟩; exact supp _ (aw g) (bw g)) cont square ontoH loc
    ((axes U supp).geometry projV square compat emb (LocalPower.symplectic Q (Fin 2))
      inside small) x nx
  exact ⟨p b,hb,by rwa [adelic_apply]⟩

end
end ACSP.Sp.Line
