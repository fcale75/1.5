import ACSP.HurwitzJointImage

/-! # A single transvection and six of its conjugates -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement
local notation "W₃" => Vec (Fin 3) F
variable (C : CentralQuotient F G) (φ : H →* G)

def walk (s : Gen → GroupSp (Fin 3) F) (l : List Gen) : W₃ :=
  l.foldr (fun w v => act (s w) v) (Sum.elim (e₃ F 2) 0)

def ReachSix (s : Gen → GroupSp (Fin 3) F) (paths : Fin 6 → List Gen) : Prop :=
  ∀ i, walk s (paths i) = Sum.elim (directions F i) 0

theorem along_walk (s : Gen → GroupSp (Fin 3) F)
    (lift : ∀ w, φ (PresentedGroup.of w) = C.π (s w))
    (seed : upper (squareMatrix (e₃ F 2)) (square_sym _) ∈ kernelImage C φ)
    (l : List Gen) : trv (walk s l) (-1) ∈ kernelImage C φ := by
  induction l with
  | nil =>
    rw [top_transvection] at seed
    exact seed
  | cons w l ih => exact image_direction C φ s lift _ ih w

theorem joint_generation {p : ℕ} [Fact p.Prime]
    (Q : CentralQuotient (ZMod p) G) (s : Gen → GroupSp (Fin 3) (ZMod p))
    (lift : ∀ w, φ (PresentedGroup.of w) = Q.π (s w))
    (eq : s false ^ 4 * s true ^ 3 = reversedExchange (ZMod p) * (s true ^ 3 * s false ^ 4))
    (seed : upper (squareMatrix (e₃ (ZMod p) 2)) (square_sym _) ∈ kernelImage Q φ)
    {paths : Fin 6 → List Gen} (all : ReachSix s paths) :
    Function.Surjective (cubic.prod φ) := by
  apply joint_onto Q
  refine six_generate _ ?_ (image_rotation Q φ s lift eq)
  intro i
  rw [← all i]
  exact along_walk Q φ s lift seed _

end
end ACSP.Hurwitz.FiniteModel
