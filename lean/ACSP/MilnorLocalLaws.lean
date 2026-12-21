import ACSP.MilnorRationalSign

/-! # Local laws giving a nontrivial adelic double class -/
namespace ACSP.Milnor
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R : Type} [Group R]

open Sp
local notation "Plane" v:max => GroupSp (Fin 1) (Kᵥ v)

structure LocalLaws (ρ : R →* M.H) where
  rational : Law F R
  finite : ∀ v : Pl, Law (Kᵥ v) (M.G v)
  charts : OpenData finite
  base : ∀ v : Pl, ∃ a : R → KTwo (Kᵥ v), ∀ x y,
    (finite v).c ((M.factor v).proj (ρ x)) ((M.factor v).proj (ρ y)) =
      change (algebraMap F (Kᵥ v)) (rational.c x y) - a x - a y + a (x*y)
  v : HeightOneSpectrum (𝓞 F)
  plane : Plane v →* M.G v
  restrict : ∃ b : Plane v → KTwo (Kᵥ v), b 1 = 0 ∧ ∀ x y,
    (finite v).c (plane x) (plane y) = (planeLaw (Kᵥ v)).c x y - b x - b y + b (x*y)

variable {ρ : R →* M.H} (A : LocalLaws ρ)

theorem LocalLaws.signed (sc : ∀ v, SecondCountableTopology (M.G v))
    (real : ∀ σ : F →+* ℝ, ∃ t : R → ZMod 2, ∀ x y,
      realBit σ (A.rational.c x y) = t x + t y - t (x*y)) :
    ∃ D : LocalDouble M, D.detected ∧
      ∃ t : R → ZMod 2, ∀ x y, D.sum (ρ x,ρ y) = signMap (t x + t y - t (x*y)) := by
  obtain ⟨P,h⟩ := A.charts.sections sc
  refine ⟨P.push sc,?_,A.rational.rational_sign P sc ρ ?_ real⟩
  · apply (P.push sc).detected_of_plane A.v A.plane
    apply P.plane_formula sc
    obtain ⟨u,one,eq⟩ := A.restrict
    obtain ⟨b,hb,eb⟩ := h A.v
    apply P.torus_of_law A.v A.plane (fun x => u x + b (A.plane x)) (by simp [one,hb])
    intro x y
    rw [eb,eq,map_mul]
    abel
  intro w
  obtain ⟨a,ea⟩ := A.base w
  obtain ⟨b,_,eb⟩ := h w
  refine ⟨fun x => a x + b ((M.factor w).proj (ρ x)),fun x y => ?_⟩
  dsimp only
  rw [eb,ea,map_mul ρ,map_mul (M.factor w).proj]
  abel

theorem LocalLaws.double (sc : ∀ v, SecondCountableTopology (M.G v))
    {G : (F →+* ℝ) → Type} [∀ σ, Group (G σ)] [∀ σ, TopologicalSpace (G σ)]
    [∀ σ, IsTopologicalGroup (G σ)] [∀ σ, SimplyConnectedSpace (G σ)]
    [∀ σ, LocallyPathConnectedSpace (G σ)]
    (i : ∀ σ, R →* G σ) (real : ∀ σ, Nonempty (RealLaw A.rational σ (i σ))) :
    HasDoubleClass ρ := by
  have : Countable Pl := by
    let S := fun n : ℕ => {v : Pl | v.asIdeal.absNorm ≤ n}
    have fin (n : ℕ) : (S n).Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    apply Set.countable_univ_iff.mp
    exact (Set.countable_iUnion fun n => (fin n).countable).mono fun v _ =>
      Set.mem_iUnion.mpr ⟨v.asIdeal.absNorm,Nat.le_refl _⟩
  obtain ⟨D,loc,t⟩ := A.signed sc (fun σ => (real σ).some.split A.rational)
  exact sign_class ρ D loc t

end
end ACSP.Milnor
