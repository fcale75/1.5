import ACSP.AlbertAxesExtension
import ACSP.AlbertBinaryForm

/-! # Embedding quaternion algebras with two prescribed parameters -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [Field K] [NonAssocRing O] [Module K O] [StarRing O]
    [Nontrivial O] [CharZero K] [IsScalarTower K O O] [SMulCommClass K O O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)


namespace Axes

def coefficients (A : Axes M) : Fin 5 → F :=
  ![-1,A.p.a,A.p.b,A.q.a,A.q.b]

include e in
theorem realize (A : Axes M)
    (split : ∀ i, ∃ y : K, y^2 = σ (A.coefficients i)) (a b : K) :
    ∃ P : N.Pair, P.a = a ∧ P.b = b := by
  obtain ⟨r,hr⟩ := split 0
  obtain ⟨s,hs⟩ := split 1
  obtain ⟨t,ht⟩ := split 2
  obtain ⟨u,hu⟩ := split 3
  obtain ⟨v,hv⟩ := split 4
  change r^2 = σ (-1) at hr
  rw [map_neg,map_one] at hr
  let L := e.axes A
  have c₁ : s^2 = L.p.a := hs.trans (A.p.extend_fst e).symm
  have c₂ : t^2 = L.p.b := ht.trans (A.p.extend_snd e).symm
  have c₃ : u^2 = L.q.a := hu.trans (A.q.extend_fst e).symm
  have c₄ : v^2 = L.q.b := hv.trans (A.q.extend_snd e).symm
  obtain ⟨i,j,eq⟩ := L.p.represents_parameters L.a L.b hr c₁ c₂ a
  obtain ⟨k,l,em⟩ := L.q.represents_parameters L.c L.d hr c₃ c₄ b
  exact ⟨⟨_,_,L.p.combine_pure i j,L.q.combine_pure k l,L.perp i j k l⟩,eq,em⟩

end Axes

end
end ACSP.Cayley.Composition
