import ACSP.NormTranslations

/-! # A simultaneous eigenbasis with unramified norm character -/
namespace ACSP.ClassSet
open Module
noncomputable section
variable {A D T K : Type} [Group A] [Group D] [CommGroup T] [Field K]
    {Γ U : Subgroup A} {i : D →* A} {n : D →* T} {O : Subgroup T}

def NormEigenform (i : D →* A) (n : D →* T) (O : Subgroup T)
    (f : Classes Γ U → K) : Prop :=
  ∃ χ : T →* Kˣ, (∀ u ∈ O, χ u = 1) ∧ (∀ u, χ u ^ 2 = 1) ∧
    ∀ g, translate K Γ U (i g) f = (χ (n g)).val • f

namespace NormTranslations
variable (H : NormTranslations U i n O)
include H

theorem character {f : Classes Γ U → K} (nz : f ≠ 0)
    (ev : ∀ g, ∃ a : K, translate K Γ U (i g) f = a • f) :
    NormEigenform i n O f := by
  have scalar (t : T) : ∃ a : K, ∀ g, n g = t → translate K Γ U (i g) f = a • f := by
    obtain ⟨u,hu⟩ := H.onto t
    obtain ⟨a,ha⟩ := ev u
    exact ⟨a,fun g hg => by rw [H.same (hg.trans hu.symm),ha]⟩
  choose c eq using scalar
  have val (g : D) : translate K Γ U (i g) f = c (n g) • f := eq _ _ rfl
  have trivial (g : D) (h : i g ∈ U) : c (n g) = 1 := by
    apply smul_left_injective K nz; dsimp only
    rw [← val,H.identity h,End.one_apply,one_smul]
  let χ : T →* K := {
    toFun := c
    map_one' := by simpa only [map_one] using trivial 1 (by rw [map_one]; exact U.one_mem)
    map_mul' := by
      intro x y
      obtain ⟨g,rfl⟩ := H.onto x
      obtain ⟨h,rfl⟩ := H.onto y
      apply smul_left_injective K nz; dsimp only
      rw [← map_mul,← val,H.product,End.mul_apply,val,map_smul,val,smul_smul,mul_comm] }
  refine ⟨χ.toHomUnits,?_,?_,val⟩
  · intro u hu
    obtain ⟨g,rfl⟩ := H.onto u
    exact Units.ext (trivial g (H.units g hu))
  intro u
  obtain ⟨g,e,h⟩ := H.squares u
  rw [← map_pow,← e]
  exact Units.ext (trivial g h)

open OddDivision
variable {J Q L : Type} [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] [CharZero L]

theorem joint [Finite (Classes Γ U)] (S : Q → Finset A) (t : J → A)
    (reps : ∀ q, Representatives U (S q))
    (comm : Pairwise (fun q r => Commute (hecke L Γ U (S q)) (hecke L Γ U (S r))))
    (ss : ∀ q, End.IsSemisimple (hecke L Γ U (S q)))
    (norm : ∀ j, t j ∈ Subgroup.normalizer (U : Set A))
    (fin : ∀ j, IsOfFinOrder (translate L Γ U (t j)))
    (ab : ∀ a b, Commute (translate L Γ U (t a)) (translate L Γ U (t b)))
    (apart : ∀ q, ∀ d ∈ S q, ∀ j, Commute d (t j))
    (away : ∀ q, ∀ d ∈ S q, ∀ g, Commute d (i g))
    (other : ∀ j g, Commute (t j) (i g)) :
    ∃ (I : Type) (B : Basis I L (Classes Γ U → L)) (χ : I → Q → L) (lam : I → J → order L),
      (∀ a q, hecke L Γ U (S q) (B a) = χ a q • B a) ∧
      (∀ a j, translate L Γ U (t j) (B a) = (lam a j).val • B a) ∧
      ∀ a, NormEigenform i n O (B a) := by
  have mix (j g) := cross (Γ := Γ) (K := L) (norm j) (H.normalizes g) (other j g)
  obtain ⟨I,B,χ,lam,e,v⟩ := joint_translations S (Sum.elim t i) reps comm ss
    (Sum.rec norm H.normalizes) (Sum.rec fin H.finite_order)
    (by
      rintro (j|g) (l|h)
      · exact ab j l
      · exact mix j h
      · exact (mix l g).symm
      · exact H.commute g h)
    (fun q d hd => Sum.rec (apart q d hd) (away q d hd))
  exact ⟨I,B,χ,fun a j => lam a (.inl j),e,fun a j => v a (.inl j),
    fun a => H.character (B.ne_zero a) fun g => ⟨_,v a (.inr g)⟩⟩

end NormTranslations
end
end ACSP.ClassSet
