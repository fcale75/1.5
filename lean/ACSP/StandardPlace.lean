import ACSP.AdelicFactor
import ACSP.RescalePlace
import ACSP.FullAlmostEverywhere

/-! # The unramified double coset on the definite quotient -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet
open scoped NumberField.AdeleRing
noncomputable section

variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

structure Standard (L : LocalGroups (HeightOneSpectrum (𝓞 F))) (v : Pl)
    (n : L.G v →* (v.adicCompletion F)ˣ) where
  chart : GL (Fin 2) (v.adicCompletion F) ≃ₜ* L.G v
  integral : ∀ g, chart g ∈ L.K v ↔ integralGL (v.adicCompletionIntegers F).toSubring g
  det : ∀ g, n (chart g) = GeneralLinearGroup.det g

namespace Standard
variable {n : L.G v →* (v.adicCompletion F)ˣ} (M : Standard L v n)

include M in
theorem dilation_det (u : (v.adicCompletion F)ˣ) :
    n (M.chart (SplitCoordinates.dilation u)) = u := by
  rw [M.det]
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change (Sp.Line.scale u).det = _
  simp [Sp.Line.scale,det_fin_two]

include M in
theorem units (u : (v.adicCompletion F)ˣ) (hu : u ∈ localUnits v) :
    ∃ g ∈ L.K v, n g = u := by
  refine ⟨_,(M.integral (SplitCoordinates.dilation u)).mpr ?_,M.dilation_det u⟩
  let O := (v.adicCompletionIntegers F).toSubring
  have h (a : (v.adicCompletion F)ˣ) (ha : a.val ∈ O) (i j : Fin 2) :
      Sp.Line.scale a i j ∈ O := by
    fin_cases i <;> fin_cases j <;> first | exact ha | exact O.zero_mem | exact O.one_mem
  exact ⟨h u hu.1,h u⁻¹ hu.2⟩

theorem exists_uniformizer (v : Pl) :
    ∃ u : (v.adicCompletion F)ˣ, Valued.v u.val = WithZero.exp (-1 : ℤ) := by
  obtain ⟨x,hx,_⟩ := LocalHamilton.uniformizer v
  have nz : x.val ≠ 0 := by
    intro h
    rw [h,map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  exact ⟨Units.mk0 x.val nz,hx⟩

def direction : L.G v :=
  M.chart (SplitCoordinates.dilation (exists_uniformizer v).choose)

theorem valuation : Valued.v (n M.direction).val = WithZero.exp (-1 : ℤ) := by
  rw [direction,M.dilation_det]
  exact (exists_uniformizer v).choose_spec

end Standard

open Filter in
def Norms.of_standard (n : ∀ v, L.G v →* (v.adicCompletion F)ˣ) (ct : ∀ v, Continuous (n v))
    (surj : ∀ v, Function.Surjective (n v))
    (ordinary : ∀ᶠ v in cofinite, Nonempty (Standard L v (n v))) : Norms (F := F) L where
  n := n
  ct := ct
  surj := surj
  units := ordinary.mono fun _ h => h.some.units

structure LocalNorms (L : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  n : ∀ v, L.G v →* (v.adicCompletion F)ˣ
  ct : ∀ v, Continuous (n v)
  surj : ∀ v, Function.Surjective (n v)
  ordinary : ∀ᶠ v in Filter.cofinite, Nonempty (Standard L v (n v))

def LocalNorms.norms (c : LocalNorms (F := F) L) : Norms (F := F) L :=
  Norms.of_standard c.n c.ct c.surj c.ordinary

end
end ACSP.LocalGroups
