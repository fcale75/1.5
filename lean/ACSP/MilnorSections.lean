import ACSP.MilnorChoice
import ACSP.MilnorModel

/-! # Regular sections from a multiplication law given on one open set -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R E : Type} [Group R] [Group E]

variable (B : ∀ v : HeightOneSpectrum (𝓞 F), Law (v.adicCompletion F) (M.G v))

structure OpenData (B : ∀ v : HeightOneSpectrum (𝓞 F), Law (v.adicCompletion F) (M.G v)) where
  U : ∀ v, Set (M.G v)
  op : ∀ v, IsOpen (U v)
  many : ∀ v, SixTranslates (U v) ⊤
  regular : ∀ v, RegularOn (B v) (U v)
  integral : ∀ᶠ v in cofinite, ∃ V : Set (M.G v), IsOpen V ∧ V ⊆ U v ∧ V ⊆ M.K v ∧
    SixTranslates V (M.K v).toSubgroup ∧
    ∀ g ∈ V, ∀ k ∈ V, g*k ∈ V → (B v).c g k ∈ integralSymbols v

variable {B} (D : OpenData B)

include D in
theorem OpenData.sections (sc : ∀ v, SecondCountableTopology (M.G v)) :
    ∃ P : LocalFamily M, ∀ v, ∃ b : M.G v → KTwo (Kᵥ v), b 1 = 0 ∧
      ∀ x y, P.c v (x,y) = (B v).c x y - b x - b y + b (x*y) := by
  classical
  let good := fun v => ∃ V : Set (M.G v), IsOpen V ∧ V ⊆ D.U v ∧ V ⊆ M.K v ∧
    SixTranslates V (M.K v).toSubgroup ∧
    ∀ g ∈ V, ∀ k ∈ V, g*k ∈ V → (B v).c g k ∈ integralSymbols v
  have sel (v : Pl) : ∃ u : M.G v → M.G v,
      localSymbols (fun p : M.G v × M.G v => ((B v).translate u).c p.1 p.2) ∧
      (good v → ∀ x ∈ M.K v, ∀ y ∈ M.K v, ((B v).translate u).c x y ∈ integralSymbols v) := by
    have := sc v
    have cp : IsCompact (M.K v : Set (M.G v)) := isCompact_iff_compactSpace.mpr (M.compact v)
    have := cp.locallyCompactSpace_of_mem_nhds_of_group ((M.K v).isOpen.mem_nhds (M.K v).one_mem)
    by_cases h : good v
    · obtain ⟨V,op,sub,inside,many,val⟩ := h
      obtain ⟨u,cu,a,b⟩ := choose_translate (D.op v) (D.many v) (M.K v) op sub many
      exact ⟨u,(B v).translate_regular (D.many v) (D.regular v) cu a,
        fun _ => (B v).translate_integral _ inside many val b⟩
    obtain ⟨u,cu,a,_⟩ := choose_translate (D.op v) (D.many v) ⊤ (D.op v) le_rfl (D.many v)
    exact ⟨u,(B v).translate_regular (D.many v) (D.regular v) cu a,fun e => (h e).elim⟩
  choose u smooth integral using sel
  let C := fun v => (B v).translate (u v)
  have ok : ∀ᶠ v in cofinite, ∀ x ∈ M.K v, ∀ y ∈ M.K v, (C v).c x y ∈ integralSymbols v :=
    D.integral.mono fun v h => integral v h
  let P : LocalFamily M := ⟨fun v p => (C v).c p.1 p.2,fun v => (C v).left,
    fun v => (C v).right,fun v => (C v).assoc,smooth,ok⟩
  exact ⟨P,fun v => ⟨fun x => (B v).c x (u v x),(B v).left _,fun _ _ => rfl⟩⟩

end
end ACSP.Milnor
