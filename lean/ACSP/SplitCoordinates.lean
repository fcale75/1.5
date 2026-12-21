import ACSP.LocalDeterminant
import ACSP.ChooseLevels

/-! # The split factor before choosing a quadratic character -/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Detection NumberField FiniteIdeles Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section

variable {F P A T D : Type} [Field F] [NumberField F] [Field P] [TopologicalSpace P]
    [Group A] [TopologicalSpace A] [Group T] [NormedDivisionRing D]
    {e : T →* A} {ν : A →* 𝔸ᶠ[F]ˣ} {i : SL P →* T}
    {c : Pˣ} {O : Subring P} {w : Factor Dˣ A}

structure SplitCoordinates (ν : A →* 𝔸ᶠ[F]ˣ) (e : T →* A)
    (i : SL P →* T) (c : Pˣ) (w : Factor Dˣ A) where
  v : Factor (GL (Fin 2) P) A
  atSL : ∀ g, v.incl (SpecialLinearGroup.toGL (twist c g)) = e (i g)
  norm : LocalDeterminant ν v
  inc : Continuous v.incl
  pr : Continuous v.proj
  vw : ∀ x, v.proj (w.incl x) = 1
  wv : ∀ y, w.proj (v.incl y) = 1

namespace SplitCoordinates
variable (L : SplitCoordinates ν e i c w)

structure Character (O : Subring P) where
  χ : 𝔸ᶠ[F]ˣ →* Hecke.C2
  lc : IsLocallyConstant χ
  trivial : ∀ a : Fˣ, χ ((data F).δ a) = 1
  ram : ∃ g, integralGL O g ∧ normSign ν χ (L.v.incl g) = true

def place (ker : e.range = ν.ker) (E : L.Character O) :
    SplitPlace O ν e i c (normSign ν E.χ) w where
  p := L.norm.p
  v := L.v
  atSL := L.atSL
  one t := L.norm.one (MonoidHom.mem_ker.mp (ker ▸ (show e t ∈ e.range from ⟨t,rfl⟩)))
  support := L.norm.support
  ram := E.ram
  inc := L.inc
  pr := L.pr
  vw := L.vw
  wv := L.wv

theorem has_character [T2Space P] [IsTopologicalRing P] [CompactSpace O] (R : UnitClasses O)
    (op : IsOpen (O : Set P)) (ct : Continuous ν) (test : TestsAway F) :
    Nonempty (L.Character O) := by
  obtain ⟨χ,lc,tr,ram⟩ := L.norm.character R op ct L.inc test
  exact ⟨⟨χ,lc,tr,ram⟩⟩

end SplitCoordinates
end
end ACSP.ClassSet
