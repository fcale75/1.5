import ACSP.DualGraph

/-!
# Identification of the split special unitary subgroup

In an arbitrary quaternionic basis with Gram matrix in the split
quadratic algebra, projection to the first factor identifies the
special subgroup of ambient isometries with SL₃. No separate
surjectivity assertion on local points is needed.
-/
namespace ACSP.SplitUnitary
open Hermitian Hermitian.Form Matrix Module
open scoped Matrix
noncomputable section

variable {P D V : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {ι : P × P →+* D} {b : Basis (Fin 3) D V} {G : GL (Fin 3) P}

structure Coordinates (H : Form D V) (ι : P × P →+* D)
    (b : Basis (Fin 3) D V) (G : GL (Fin 3) P) : Prop where
  inj : Function.Injective ι
  st : ∀ a, star (ι a) = ι (bar P a)
  gram : ∀ i j, H.h (b i) (b j) = ι (G.val i j,G.val j i)

namespace Coordinates

variable (C : Coordinates H ι b G)

include C in
theorem test (M : SpecialLinearGroup (Fin 3) (P × P)) :
    H.Preserves (columnAction ι b M) ↔ M = graph G (left M) :=
  (unitary_iff H b ι (bar P) (pair G.val G.valᵀ) C.st C.gram C.inj M).trans (graph_iff G M)

def inclusion (C : Coordinates H ι b G) : SpecialLinearGroup (Fin 3) P →* H.group :=
  ((columnAction ι b).comp (graph G)).codRestrict H.group (fun X =>
    (C.test _).mpr (by rw [left_graph]))

theorem apply_basis (X : SpecialLinearGroup (Fin 3) P) (j : Fin 3) :
    (C.inclusion X).val (b j) = combine ι b (graph G X).val j :=
  columnAction_apply ι b _ j

theorem injective : Function.Injective C.inclusion := by
  intro X Y h
  have e : columnAction ι b (graph G X) = columnAction ι b (graph G Y) := congrArg Subtype.val h
  exact congrArg left (columnAction_injective ι b C.inj e)

theorem range : C.inclusion.range = H.special ι b := by
  ext g
  rw [special_iff]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨graph G X,rfl⟩
  rintro ⟨M,h⟩
  have pres : H.Preserves (columnAction ι b M) := h ▸ g.property
  refine ⟨left M,Subtype.ext ?_⟩
  change columnAction ι b (graph G (left M)) = g.val
  rw [← (C.test M).mp pres,← h]

def equiv (C : Coordinates H ι b G) :
    SpecialLinearGroup (Fin 3) P ≃* H.special ι b :=
  MulEquiv.ofBijective
    (C.inclusion.codRestrict (H.special ι b) (fun X => C.range ▸ ⟨X,rfl⟩))
    ⟨fun _ _ e => C.injective (congrArg Subtype.val e),by
      rintro ⟨g,hg⟩
      rw [← C.range] at hg
      obtain ⟨X,e⟩ := hg
      exact ⟨X,Subtype.ext e⟩⟩

theorem equiv_apply (X : SpecialLinearGroup (Fin 3) P) : (C.equiv X).val = C.inclusion X := rfl

end Coordinates
end
end ACSP.SplitUnitary
