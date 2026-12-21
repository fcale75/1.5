import ACSP.MilnorSections

/-! # Constructing the rational extension and its compatible local sections -/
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

open Sp
variable {ρ : R →* M.H} {P : LocalFamily M}

theorem Law.specialize (A : Law F R) (ρ : R →* M.H) (P : LocalFamily M)
    (h : ∀ v : Pl, ∃ b : R → KTwo (Kᵥ v), b 1 = 0 ∧ ∀ x y,
      P.c v ((M.factor v).proj (ρ x),(M.factor v).proj (ρ y)) =
        change (algebraMap F (Kᵥ v)) (A.c x y) - b x - b y + b (x*y)) :
    A.cover.compatible P ρ := by
  intro v
  obtain ⟨b,one,e⟩ := h v
  let j := change (algebraMap F (Kᵥ v))
  refine ⟨fun x => j x.coord - b x.base,fun x y => ?_,fun z => ?_⟩
  · change j x.coord - b x.base + (j y.coord - b y.base) -
      (j (x*y).coord - b (x.base*y.base)) =
      P.c v ((M.factor v).proj (ρ x.base),(M.factor v).proj (ρ y.base))
    rw [e,coord_mul,map_sub,map_add]
    unfold j
    abel
  change j z - b 1 = j z
  rw [one,sub_zero]

local notation "Plane" v:max => GroupSp (Fin 1) (Kᵥ v)

theorem LocalFamily.torus_of_law (P : LocalFamily M) (v : Pl)
    (f : Plane v →* M.G v) (b : Plane v → KTwo (Kᵥ v)) (one : b 1 = 0)
    (eq : ∀ x y, P.c v (f x,f y) =
      (planeLaw (Kᵥ v)).c x y - b x - b y + b (x*y)) : P.torus v f := by
  let W := (planeLaw (Kᵥ v)).adjust b one
  refine ⟨W.read,fun x y => ?_,fun a t => Or.inl ?_⟩
  · rw [Law.read_mul,sub_sub_cancel,eq]
    rfl
  exact ((planeLaw _).read_adjust b one (RankOne.relation 0 a t)).trans (read_relation _ _)

variable {B : ∀ v : HeightOneSpectrum (𝓞 F), Law (v.adicCompletion F) (M.G v)}

/-- The rational multiplication law only needs to agree with each
local one up to a change of section. The same applies on the plane. -/
theorem OpenData.model (D : OpenData B) (sc : ∀ v, SecondCountableTopology (M.G v))
    (A : Law F R) (ρ : R →* M.H)
    (base : ∀ v : Pl, ∃ a : R → KTwo (Kᵥ v), a 1 = 0 ∧ ∀ x y,
      (B v).c ((M.factor v).proj (ρ x)) ((M.factor v).proj (ρ y)) =
        change (algebraMap F (Kᵥ v)) (A.c x y) - a x - a y + a (x*y))
    (real : ∀ σ : F →+* ℝ, Nonempty (RealCoverAt A.cover σ))
    (v : Pl) (f : Plane v →* M.G v) (u : Plane v → KTwo (Kᵥ v)) (one : u 1 = 0)
    (eq : ∀ x y, (B v).c (f x) (f y) =
      (planeLaw (Kᵥ v)).c x y - u x - u y + u (x*y)) : Nonempty (Model ρ) := by
  obtain ⟨P,h⟩ := D.sections sc
  refine ⟨⟨Extension A,A.proj,A.cover,P,A.specialize ρ P ?_,real,v,f,?_⟩⟩
  · intro w
    obtain ⟨a,ha,ea⟩ := base w
    obtain ⟨b,hb,eb⟩ := h w
    refine ⟨fun x => a x + b ((M.factor w).proj (ρ x)),by simp [ha,hb],fun x y => ?_⟩
    dsimp only
    rw [eb,ea,map_mul ρ,map_mul (M.factor w).proj]
    abel
  obtain ⟨b,hb,eb⟩ := h v
  apply P.torus_of_law v f (fun x => u x + b (f x)) (by simp [one,hb])
  intro x y
  rw [eb,eq,map_mul f]
  abel

end
end ACSP.Milnor
