import ACSP.Schrodinger

/-!
# The metaplectic input to the rank-one argument

Use the two-variable Weil representation on Sp₄ in characteristic
two and on its nonsplit cover in odd characteristic. Its covariance is stated only for the Schrödinger
operators on P². The embedding into Sp₆ and all the identities
needed for the comparison on a slice are proved separately.
-/
namespace ACSP.Sp.Jacobi
open Matrix Slices Shear Weil Cover
open scoped Matrix
noncomputable section
variable {P k E : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [Group E] [TopologicalSpace E] {ψ : P → kˣ} {lc : IsLocallyConstant ψ} {c : P}

structure WeilCover (lc : IsLocallyConstant ψ) (c : P) (E : Type*) [Group E]
    [TopologicalSpace E] where
  p : E →* GroupSp (Fin 2) P
  σ : E
  cover : Cover.Minimal p σ
  ω : E →* S k P ≃ₗ[k] S k P
  smooth : ∀ f, IsLocallyConstant (fun g => ω g f)
  neg : ∀ f, ω σ f = -f
  covariance : ∀ g v t,
    ω g * schrodinger lc c v t = schrodinger lc c (act (p g) v) t * ω g
  shear : ∀ (B : Matrix (Fin 2) (Fin 2) P) (h : B.IsSymm), ∃ g, p g = upper B h ∧
    ∀ f x, (ω g f).val x = (ψ (c * (x ⬝ᵥ B *ᵥ x)) : k) * f.val x
  changeVars : (2:k) = 0 → ∀ A : GL (Fin 2) P, ∃ g, p g = levi A ∧
    ∀ f x, (ω g f).val x = f.val (A.valᵀ *ᵥ x)

namespace WeilCover
variable (M : WeilCover lc c E)

def lifts : Set E :=
  {g | ∃ B : Matrix (Fin 2) (Fin 2) P, ∃ h : B.IsSymm, M.p g = upper B h ∧
    ∀ f x, (M.ω g f).val x = (ψ (c * (x ⬝ᵥ B *ᵥ x)) : k) * f.val x}

theorem generators : Subgroup.normalClosure (M.p '' M.lifts) = ⊤ := by
  have eq : M.p '' M.lifts = uppers (Fin 2) P := by
    ext a
    constructor
    · rintro ⟨g,⟨B,h,eq,_⟩,rfl⟩
      exact ⟨B,h,eq⟩
    rintro ⟨B,h,rfl⟩
    obtain ⟨g,eq,f⟩ := M.shear B h
    exact ⟨g,⟨B,h,eq,f⟩,eq⟩
  rw [eq,normal_generation]

def model : SliceModel ψ 0 1 c E (GroupSp (Fin 2) P) (Four P × P) (S k P) where
  p := M.p
  σ := M.σ
  cover := M.cover
  ι := complement P
  cont := continuous_complement
  ω := M.ω
  smooth := M.smooth
  neg := M.neg
  val := Schwartz.evaluate (coordinates P)
  inj := Schwartz.injective _
  onto := Schwartz.onto _
  a q := element q.1 q.2
  b q := schrodinger lc c q.1 q.2
  cov g q := ⟨(act (M.p g) q.1,q.2),normalize _ _ _,M.covariance _ _ _⟩
  ops := by
    rintro ⟨v,t⟩ u
    refine ⟨shift v u,block v t,symmetric v t,?_,fun f => ?_⟩
    · exact congrArg (fun A => upper (block v t) (symmetric v t) * levi A) (translation_eq v u)
    rw [phase_trace]
    exact on_slice lc c v t f u
  rows := by
    intro j t
    obtain ⟨v,r,h,fix⟩ := modulations j t
    refine ⟨(v,r),?_,fun f u => ?_⟩
    · change element v r = _
      rw [element,translation,fix,slide_self,map_one,mul_one]
      exact Subtype.ext (congrArg (fun B : Mat P => fromBlocks 1 B 0 1) h)
    rw [← h,phase_trace]
    have e := on_slice lc c v r f u
    rw [fix] at e
    exact e
  S := M.lifts
  gen := M.generators
  lifts := by
    rintro g ⟨B,h,p,eq⟩
    refine ⟨pad B,pad_symm h,?_,fun f u => ?_⟩
    · rw [p,lift_upper]
    rw [pad_phase]
    exact eq f (free u)

theorem at_origin (two : (2:k) = 0) : M.model.AtOrigin := by
  intro A r h
  obtain ⟨g,e,ev⟩ := M.changeVars two (tailGL h)
  refine ⟨g,?_,fun f => ?_⟩
  · change complement P (M.p g) = _
    rw [e,lift_levi A r h]
  have z : free (basePoint P) = 0 := by
    funext i
    fin_cases i <;> simp [free,basePoint,first]
  change (M.ω g f).val (free (basePoint P)) = f.val (free (basePoint P))
  rw [z,ev,mulVec_zero]

end WeilCover
end
end ACSP.Sp.Jacobi

