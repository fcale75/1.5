import ACSP.OppositePoints
import ACSP.EvaluationAction

/-!
# Comparing reflection values

An involution on an evaluation sequence maps to the interchange of the
coordinates of k × k. The map on the middle term takes the values of a
retraction on a lift and its image. On fixed classes their difference
is independent of the retraction.
-/
namespace ACSP.Inversion.ReflectionEvaluation
noncomputable section
variable {k M Z : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z]

def pair (k : Type) [Field k] : Evaluation k (k × k) k where
  ι := LinearMap.prod LinearMap.id LinearMap.id
  π := LinearMap.snd k k k - LinearMap.fst k k k
  inj := fun _ _ h => congrArg Prod.fst h
  surj := fun b => ⟨(0,b),sub_zero b⟩
  exact := by
    ext ⟨a,b⟩
    change b - a = 0 ↔ ∃ x : k, (x,x) = (a,b)
    rw [sub_eq_zero]
    exact ⟨fun e => ⟨a,Prod.ext rfl e.symm⟩,by rintro ⟨x,h⟩; cases h; rfl⟩

def swap (k : Type) [Field k] : (k × k) →ₗ[k] k × k :=
  (LinearMap.snd k k k).prod (LinearMap.fst k k k)

variable (D : Evaluation k M Z) (s : M →ₗ[k] M) (inv : Function.Involutive s)
  (rigid : ∀ a, s (D.ι a) = D.ι a)

def compare (inv : Function.Involutive s) (rigid : ∀ a, s (D.ι a) = D.ι a) : Pull D (pair k) s (swap k) where
  middle := (Action.retract D).prod ((Action.retract D).comp s)
  classes := (Action.retract D).comp ((s - LinearMap.id).comp (Action.lift D))
  base a := by
    change (Action.retract D (D.ι a), Action.retract D (s (D.ι a))) = (a,a)
    rw [rigid,Action.retracted]
  comm w := Prod.ext rfl (congrArg (Action.retract D) (inv w))
  over w := by
    change Action.retract D (s w) - Action.retract D w =
      Action.retract D (s (Action.lift D (D.π w)) - Action.lift D (D.π w))
    rw [← map_sub]
    have h : w - Action.lift D (D.π w) ∈ D.π.ker := by
      rw [LinearMap.mem_ker,map_sub,Action.lifted,sub_self]
    rw [D.exact] at h
    obtain ⟨c,hc⟩ := h
    have e := rigid c
    rw [hc,map_sub] at e
    congr 1
    rw [sub_eq_iff_eq_add.mp e]
    abel

theorem computes {z : Z} {a : k} (e : D.Value s z a) :
    (compare D s inv rigid).classes z = a := by
  change Action.retract D (s (Action.lift D z) - Action.lift D z) = a
  rw [e.lift rigid (Action.lifted D z),Action.retracted]

theorem invariant [CharP k 2] (w : M) :
    (compare D s inv rigid).classes (D.π (s w)) =
    (compare D s inv rigid).classes (D.π w) := by
  rw [← (compare D s inv rigid).over,← (compare D s inv rigid).over,
    (compare D s inv rigid).comm]
  generalize (compare D s inv rigid).middle w = x
  change x.1 - x.2 = x.2 - x.1
  rw [← neg_sub x.2 x.1,CharTwo.neg_eq]

end
end ACSP.Inversion.ReflectionEvaluation
