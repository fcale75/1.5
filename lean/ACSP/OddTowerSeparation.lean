import ACSP.OddTowerPlaneTest
import ACSP.LargerPlane
import ACSP.Transfer

/-! # Separation by restriction after translation away from one place

The open subgroup in the position argument fixes the chosen vector
through its component at v. Removing that component on the right
therefore leaves the vector unchanged. -/
namespace ACSP.Detection
open Kernel Topology Sp
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {Γ E G F B I P Q : Type*} [Group Γ] [Group E] [Group G] [Group F] [Group B]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] [TopologicalSpace F] [IsTopologicalGroup F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Field P] [CharZero P]
    [NontriviallyNormedField Q] [CharZero Q] [CompleteSpace Q]
    {p : E →* G} {j : Γ →* E} {q : F →* B} {φ : F →* E} {η : B →* G}
    {w : Factor (GroupSp I P) G} {v : Factor (GroupSp I Q) G} {s t : E}

theorem separate_at [CompactSpace p.ker]
    (dense : DenseRange j) (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (K : Subgroup G) (cp : IsCompact (K : Set G))
    (small : (K : Set G) ∈ 𝓝 1)
    (ref : SplitReflection p w v s) (torus : SplitTorus p v s t)
    (apart : ∀ g, v.proj (w.incl g) = 1)
    (ct : Continuous v.part) (cont : Continuous φ)
    (square : ∀ a, p (φ a) = η (q a)) (ontoH : Function.Surjective q)
    (l : Factor (GroupSp (Fin 3) Q) B)
    (compat : ∀ b, η (l.incl (l.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp l.incl)) (inside : p t ∈ (η.comp l.incl).range)
    (pos : ∀ D : OpenSubgroup G, v.proj.ker ≤ D.toSubgroup → CoordinatePosition j p φ v s D)
    (ι : GroupSp (Fin 3) Q →* GroupSp I Q) (inc : ∀ g, η (l.incl g) = v.incl (ι g))
    (k : Type) [Field k] :
    PlaneTest.Separates (((adelic k onto (ker_inner p)).comp v.incl).comp ι)
      ((adelic k ontoH (ker_inner q)).comp l.incl) := by
  have : Group.IsPerfect (GroupSp (Fin 3) Q) := Sp.perfect
  let ρ := adelic k onto (ker_inner p)
  intro x nx
  let D := componentFix ρ (smooth_adelic onto op (ker_inner p)) _ ct x
  have sub : v.proj.ker ≤ D.toSubgroup := by
    intro g hg
    change ρ (v.incl (v.proj g)) x = x
    rw [MonoidHom.mem_ker.mp hg,map_one,map_one]
    rfl
  have aw : (w.incl.range : Set G) ⊆ D := by
    rintro _ ⟨g,rfl⟩
    exact sub (MonoidHom.mem_ker.mpr (apart g))
  have geo := (pos D sub).geometry ct square compat emb
    (LocalPower.symplectic Q (Fin 3)) inside small
  obtain ⟨a,ha,nz⟩ := ref.coordinate torus dense proper op onto K cp D aw cont square ontoH l geo x nx
  let b := p a * (v.incl (v.proj (p a)))⁻¹
  have vb : v.proj b = 1 := by unfold b; rw [map_mul,map_inv,v.left,mul_inv_cancel]
  have eq : ρ b x = onX E p.ker k a x := by
    change ρ (v.incl (v.proj (p a))) x = x at ha
    calc
      _ = ρ b (ρ (v.incl (v.proj (p a))) x) := by rw [ha]
      _ = ρ (p a) x := by rw [← LinearEquiv.mul_apply,← map_mul]; unfold b; rw [inv_mul_cancel_right]
      _ = _ := by unfold ρ; rw [adelic_apply]
  refine ⟨(restrictX k cont square).comp (ρ b).toLinearMap,?_,?_⟩
  · change restrictX k cont square (ρ b x) ≠ 0
    rwa [eq]
  intro g z
  change restrictX k cont square (ρ b (ρ (v.incl (ι g)) z)) = _
  rw [← LinearEquiv.mul_apply,← map_mul,← (v.apart (ι g) b vb).eq,
    map_mul,LinearEquiv.mul_apply,← inc]
  exact restrict_adelic onto ontoH cont square (l.incl g) (ρ b z)

end
end ACSP.Detection
