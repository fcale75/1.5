import ACSP.HurwitzWeilCoordinates

/-!
# One comparison on the whole level suffices for all cubic pieces

Projection onto a Weil coordinate need not preserve the cubic
character. Only its equivariance for the symplectic factor matters.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words CentralRestriction LevelCharacters groupCohomology
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D E : Formulas F k)

abbrev onLevel (k : Type) [Field k] := (R.full k).comp (MonoidHom.inr C₃ G)

theorem piece_separation (coords : Coordinates C D E (onLevel R k)) (t : k) :
    Separates (M := ↥(R.piece t)) (evenAction C D) (evenAction C E)
      (R.onPiece t) (R.fixed t) := by
  intro x hx
  have nx : ¬ ∀ g, onLevel R k g x.val = x.val :=
    fun h => hx (fun g => Subtype.ext (h g))
  rcases detect C D E _ coords x.val nx with d|e
  · obtain ⟨b,h,n⟩ := even_coordinate C D _ x.val d
    exact ⟨_,b.comp (R.piece t).subtype,.inl rfl,fun g v => h g v.val,n⟩
  obtain ⟨b,h,n⟩ := even_coordinate C E _ x.val e
  exact ⟨_,b.comp (R.piece t).subtype,.inr rfl,fun g v => h g v.val,n⟩

structure Comparisons (t : k) (root : t^2+t+1 = 0) where
  left : Generated C D
  right : Generated C E
  coords : Coordinates C D E (onLevel R k)
  no : Subsingleton (equivariant (Rep.trivial k H k) N)
  plain₁ : Subsingleton (maps (R.coefficients (simpleAction C D) 1) N)
  plain₂ : Subsingleton (maps (R.coefficients (simpleAction C E) 1) N)
  even₁ : finrank k (H1 (R.coefficients (evenAction C D) (character t root))) = 1
  even₂ : finrank k (H1 (R.coefficients (evenAction C E) (character t root))) = 0

variable {t : k} {root : t^2+t+1 = 0}

def data (A : Comparisons R C D E t root)
    (m : Models (simpleAction C D) (simpleAction C E) (evenAction C D) (evenAction C E)) :
    LevelData R t root (simpleAction C D) (simpleAction C E) (evenAction C D) (evenAction C E) :=
  ⟨m,piece_separation R C D E A.coords 1,piece_separation R C D E A.coords t,
    A.no,A.plain₁,A.plain₂,A.even₁,A.even₂⟩


end
end ACSP.Hurwitz.FiniteModel
