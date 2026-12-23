import ACSP.HurwitzCubicLift

/-! # It suffices to match the two kernels on integral matrices -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Words LevelSpace FiniteModel Sp Sp.Parameter.Depth CentralRestriction
noncomputable section
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    {P : Type} [NontriviallyNormedField P] {O : Subring P}
    {F J : Type} [Field F] [Fintype F] [Group J] {N : Subgroup H}
    {R : Reduction N J} {C : CentralQuotient F J}
    {L : LinearLift R C} {π : Pˣ} {mem : π.val ∈ O} {D : Tower δ U (Fin 3) O}
local notation "Γ₀" => D.gamma mem 1

def FirstReduction.of_kernels (L : LinearLift R C) (D : Tower δ U (Fin 3) O)
    (mem : π.val ∈ O) (φ : Linear →* S) (inj : Function.Injective φ)
    (integral : D.gamma mem 1 ≤ φ.range)
    (away : ∀ a, δ (φ a) ∈ D.B ↔ cubic (L.q a) = 1)
    (here : ∀ a, Principal O (π.val^1) (D.place.proj (δ (φ a))) ↔ L.r a = 1) :
    FirstReduction L D mem := by
  have e (a : Linear) : φ a ∈ D.gamma mem 1 ↔ a ∈ L.level := by
    rw [D.member,away,here,L.mem]
  let b := (φ.comp L.level.subtype).codRestrict (D.gamma mem 1)
    (fun x => (e x.val).mpr x.property)
  have bij : Function.Bijective b := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    intro y
    obtain ⟨x,h⟩ := integral y.property
    exact ⟨⟨x,(e x).mp (h.symm ▸ y.property)⟩,Subtype.ext h⟩
  exact ⟨φ,MulEquiv.ofBijective b bij,fun _ => rfl,fun a => (away a).mpr,
    fun a => (here a).mpr⟩

def atProjective (cover : HoroballCover) (V : Subgroup Projective) :
    V.comap wordMap ≃* V := by
  apply MulEquiv.ofBijective (wordMap.subgroupComap V)
  constructor
  · intro x y h
    exact Subtype.ext ((word_bijective cover).1 (congrArg Subtype.val h))
  intro y
  obtain ⟨w,hw⟩ := word_surjective y.val
  exact ⟨⟨w,show wordMap w ∈ V from hw.symm ▸ y.property⟩,Subtype.ext hw⟩

def firstProjective (M : FirstReduction L D mem) (cover : HoroballCover)
    (V : Subgroup Projective) (eq : V.comap wordMap = N) :
    (Γ₀) ≃* V :=
  M.words.trans ((MulEquiv.subgroupCongr eq.symm).trans (atProjective cover V))

end
end ACSP.Hurwitz.Arithmetic
