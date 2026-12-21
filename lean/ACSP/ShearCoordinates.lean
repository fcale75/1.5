import ACSP.ShearBasis
import ACSP.ShearAction

/-!
# Choosing coordinates and the compact projection for one frequency

The only local group formulas used are the shear relation and the
trace pairing. A compact set in the parameter space can be enclosed
in one averaging subgroup. The subgroup may depend on the frequency
but is chosen independently of the vector.
-/
namespace ACSP.Shear
open Matrix Filter Topology Frequency
open scoped Matrix

variable {P G k I V : Type*} [Field P] [TopologicalSpace P]
    [Group G] [Field k] [AddCommGroup V] [Module k V]
    {t : P} {K : Set (Mat P)} {ψ : P → kˣ} {F : Places k G I}

/-- In the original coordinates, U changes the basis in the Lagrangian.
The maps on matrices can be extended arbitrarily outside their domains. -/
structure Coordinates (F : Places k G I) (t : P) (K : Set (Mat P)) (ψ : P → kˣ) where
  shear : ∀ i, Mat P → F.N i
  char : ∀ i, Mat P → (F.N i →* kˣ)
  pairing : ∀ i (M B : Mat P), B.IsSymm → char i M (shear i B) = ψ (trace (M * B))
  levi : ∀ i, Mat P → Mat P → F.P i
  one : ∀ i U, IsUnit U → levi i U 1 = 1
  relation : ∀ i U, IsUnit U → ∀ n, ∀ X ∈ K, ∀ B : Mat P, B.IsSymm →
    (shear i (U * B * Uᵀ)).val⁻¹ * (levi i U (g t n X)).val *
      (shear i (U * B * Uᵀ)).val =
      (shear i (U * (g t n X * B * (g t n X)ᵀ - B) * Uᵀ)).val * (levi i U (g t n X)).val

variable (ρ : G →* V ≃ₗ[k] V) (A : Coordinates F t K ψ)

def High (i : I) (χ : F.N i →* kˣ) : Prop :=
  ∃ M : Mat P, M.IsSymm ∧ 1 < M.rank ∧ A.char i M = χ

def CanAverage (i : I) (χ : F.N i →* kˣ) (H : Subgroup (F.N i)) : Prop :=
  ∀ x : V, FiniteOrbit ((ρ.comp (F.N i).subtype).comp H.subtype) (χ.comp H.subtype) x

def Ready (i : I) (χ : F.N i →* kˣ) (H : Subgroup (F.N i)) : Prop :=
  ∃ (U : Mat P) (C : Chart P G t K), IsUnit U ∧
    (∀ M, C.levi M = (A.levi i U M).val) ∧
    (∀ B, C.shear B ∈ F.N i) ∧
    ∀ n, ∀ X ∈ K, ∃ h : H,
      h.val.val = C.shear (diff t n (R C.a C.b) X) ∧
      χ h.val = ψ (trace (D C.a C.b C.c * diff t n (R C.a C.b) X))

omit [TopologicalSpace P] in
theorem symmetric {B : Mat P} (h : B.IsSymm) (U : Mat P) : (U * B * Uᵀ).IsSymm := by
  unfold Matrix.IsSymm at *
  rw [transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

variable [IsTopologicalRing P] [NeZero (2 : P)]

theorem choose_level (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (enclose : ∀ i (M : Mat P), M.IsSymm → ∀ T : Set (Mat P), IsCompact T →
      ∃ H : Subgroup (F.N i), (∀ B ∈ T, A.shear i B ∈ H) ∧ CanAverage ρ i (A.char i M) H)
    (i : I) (χ : F.N i →* kˣ) :
    ∃ H : Subgroup (F.N i), High A i χ → CanAverage ρ i χ H ∧ Ready A i χ H := by
  by_cases h : High A i χ
  · obtain ⟨M,hm,rank,rfl⟩ := h
    obtain ⟨U,a,b,c,unit,ha,hb,diag⟩ := diagonalize M hm rank
    obtain ⟨T,cp,all⟩ := bounded ht lim compact (R a b)
    have cont : Continuous (fun B : Mat P => U * B * Uᵀ) := by fun_prop
    obtain ⟨H,sub,finite⟩ := enclose i M hm _ (cp.image cont)
    let C : Chart P G t K := {
      a, b, c, ha, hb
      levi := fun L => (A.levi i U L).val
      shear := fun B => (A.shear i (U * B * Uᵀ)).val
      one := by rw [A.one i U unit]; rfl
      relation := fun n X hX => A.relation i U unit n X hX _
        ((isSymm_diagonal _).smul _)
    }
    refine ⟨H,fun _ => ⟨finite,U,C,unit,fun _ => rfl,
      fun B => (A.shear i (U * B * Uᵀ)).property,?_⟩⟩
    intro n X hX
    let B := diff t n (R a b) X
    have sym : (Z t n (R a b)).IsSymm := (isSymm_diagonal _).smul _
    have hs : B.IsSymm := (symmetric sym (g t n X)).sub sym
    have mem := sub _ ⟨B,all n X hX,rfl⟩
    refine ⟨⟨_,mem⟩,rfl,?_⟩
    change A.char i M (A.shear i (U * B * Uᵀ)) = ψ (trace (D a b c * B))
    rw [A.pairing i M _ (symmetric hs U),trace_change,diag]
  · exact ⟨⊥,fun h' => (h h').elim⟩

end ACSP.Shear
