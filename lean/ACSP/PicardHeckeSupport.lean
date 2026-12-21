import ACSP.JointSupport
import ACSP.PicardFrobenius

/-! # Exclusion of Hecke support by a good split prime

The two geometric inputs are separate. Attachment describes the eigenvalues
of the spherical operators. Generic vanishing rules out a joint eigenvector
if one good prime has the required ratios at every factor.
-/
namespace ACSP.Picard.Sim
open NumberField IsDedekindDomain FiniteIdeles Auxiliary LocalInertia Matrix Polynomial
open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd
open scoped Matrix
noncomputable section
variable {k V Z : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing Z]
    {I J L : Type} [Field L] [NumberField L] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 L)

/-- The three spherical operators are normalized as elementary symmetric functions. -/
def satakePolynomial (c : Fin 3 → k) : k[X] :=
  X^3 - C (c 0) * X^2 + C (c 1) * X - C (c 2)

structure SphericalAction (k V L J : Type) [Field k] [AddCommGroup V] [Module k V]
    [Field L] [NumberField L] where
  bad : Set ℕ
  finite : bad.Finite
  op : HeightOneSpectrum (𝓞 L) → J → Fin 3 → Module.End k V

variable (D : SphericalAction k V L J)

def SphericalAction.eigen (y : V) (e : Pl → J → Fin 3 → k) : Prop :=
  ∀ v, below v ∉ D.bad → ∀ i r, D.op v i r y = e v i r • y

def SphericalAction.vanishing (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ y e, D.eigen y e → ∀ (v : Pl) [Fact (below v).Prime], degreeOne v →
    below v ∉ D.bad → SplitAt L (below v) → (below v : ZMod ℓ) = 1 →
    (∀ i, genericTriple (below v) (satakePolynomial (e v i))) → y = 0

variable (j : AlgebraicClosure L →+* AlgebraicClosure ℚ_[p]) (place : J → I)
    (χ : Torus ℚ_[p] I →* kˣ) (m : ℕ) (a : Z →+* Module.End k V) (θ : Z →+* k)

def SphericalAction.attachment : Prop :=
  ∀ y, y ≠ 0 → survivesAt a θ y → (∀ z, ∃ c : k, a z y = c • y) →
  ∀ e, D.eigen y e →
    ∃ ρ : J → Galois L →* GL (Fin 3) k, (∀ i, IsLocallyConstant (ρ i)) ∧
      matchesUnit j ρ place χ m ∧ ∃ S : Set ℕ, S.Finite ∧
      ∀ (v : Pl) [Fact (below v).Prime], degreeOne v → below v ∉ S →
        below v ∉ D.bad → SplitAt L (below v) →
        ∀ i, (ρ i (frobeniusAt v)).val.charpoly = satakePolynomial (e v i)

def GoodComparison (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Normal ℚ L)
    (ι : L →+* ℚ_[p]) (j : AlgebraicClosure L →+* AlgebraicClosure ℚ_[p]),
    (∀ x : L, j (algebraMap L (AlgebraicClosure L) x) =
      algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (ι x)) ∧
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (place : J → I)
      (D : SphericalAction k V L J) (T : Set (Module.End k V)),
    (∀ b ∈ T, ∀ c ∈ T, ∀ y, b (c y) = c (b y)) ∧
    (∀ z, a z ∈ T) ∧ (∀ v i r, D.op v i r ∈ T) ∧
    (∀ x, ∃ U : Submodule k V, FiniteDimensional k U ∧ preserves T U ∧ x ∈ U) ∧
    D.attachment j place χ m a θ ∧ D.vanishing ℓ

variable [IsAlgClosed k] [CharP k ℓ]

theorem GoodComparison.kill (ne : ℓ ≠ p)
    (dist : DistinctOnUnits χ (direction (t := p) ℚ_[p] m))
    (comp : GoodComparison χ m a θ ℓ) (x : V) : ∃ z, θ z ≠ 0 ∧ a z x = 0 := by
  classical
  by_contra! surv
  obtain ⟨L,_,_,_,ι,j,base,J,_,_,place,D,T,comm,incl,ops,fin,attach,van⟩ := comp
  obtain ⟨U,fd,st,hx⟩ := fin x
  obtain ⟨y,_,ny,sy,ev⟩ := joint_support a θ T comm incl fd st hx surv
  choose e he using fun v i r => ev _ (ops v i r)
  have eig : D.eigen y e := fun v _ => he v
  obtain ⟨ρ,lc,loc,S,fs,unr⟩ := attach y ny sy (fun z => ev _ (incl z)) e eig
  obtain ⟨v,hv,deg,out,split,one,gen⟩ :=
    generic_prime ι j base ρ place ne lc χ m dist loc _ (fs.union D.finite)
  have good : below v ∉ D.bad := fun h => out (Or.inr h)
  apply ny
  apply van y e eig v deg good split one
  intro i
  rw [← unr v deg (fun h => out (Or.inl h)) good split i]
  exact gen i

end
end ACSP.Picard.Sim
