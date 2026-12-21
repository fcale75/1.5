import ACSP.ThetaCyclic

/-!
# The integral ball and the conductor of the additive character

The eigenvalue of an integral operator on the translate by m is
the value of the character on the symplectic pairing with m.
The conductor condition therefore recovers every coordinate of m
modulo the ring of integers.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k P I : Type} [Field k] [Field P] [Fintype I] [DecidableEq I]
    {ψ : Multiplicative P →* kˣ} {O : Subring P}

def lattice (O : Subring P) : Set (Vec I P) := {v | ∀ i, v i ∈ O}

structure SelfDual (O : Subring P) (ψ : Multiplicative P →* kˣ) : Prop where
  integral : ∀ a ∈ O, ψ (.ofAdd a) = 1
  detect : ∀ a : P, (∀ b ∈ O, ψ (.ofAdd (a*b)) = 1) → a ∈ O

variable [CharZero P]

theorem weight_eq (m : Vec I P) (l : lattice O (I := I)) :
    Theta.weight (phase ψ) (lattice O) m l = (ψ (.ofAdd (form m l)) : k) := by
  have e : form m l / 2 = form m l + form l m / 2 := by rw [skew l.val m]; ring
  rw [Theta.weight,phase,phase,div_eq_iff (ψ _).ne_zero,e,ofAdd_add,map_mul,Units.val_mul]

theorem SelfDual.separates (h : SelfDual O ψ) :
    Theta.Separates (phase ψ) (lattice O (I := I)) := by
  intro m n eq
  have trivial (l : Vec I P) (hl : l ∈ lattice O) : ψ (.ofAdd (form (m-n) l)) = 1 := by
    have e := congrFun eq ⟨l,hl⟩
    rw [weight_eq,weight_eq] at e
    have e' : ψ (.ofAdd (form m l)) = ψ (.ofAdd (form n l)) := Units.ext e
    rw [show form (m-n) l = form m l - form n l from sub_dotProduct _ _ _,
      ofAdd_sub,map_div,e',div_self']
  obtain ⟨a,b,ab⟩ := Sp.split (m-n)
  rw [ab] at trivial ⊢
  have single (i : I) (x : P) (hx : x ∈ O) (j : I) : (Pi.single i x : I → P) j ∈ O := by
    by_cases p : j = i
    · simpa [p] using hx
    simp [Pi.single_eq_of_ne p]
  rintro (i|i)
  · apply h.detect (a i)
    intro x hx
    have e := trivial (Sum.elim (0 : I → P) (Pi.single i (-x) : I → P)) (by
      rintro (j|j)
      · exact O.zero_mem
      exact single i _ (O.neg_mem hx) j)
    simpa only [form_pair,dotProduct_zero,add_zero,dotProduct_single,mul_neg,neg_neg] using e
  · apply h.detect (b i)
    intro x hx
    have e := trivial (Sum.elim (Pi.single i x : I → P) (0 : I → P)) (by
      rintro (j|j)
      · exact single i _ hx j
      exact O.zero_mem)
    simpa only [form_pair,dotProduct_zero,neg_zero,zero_add,dotProduct_single] using e

variable [TopologicalSpace P] [IsTopologicalRing P]
    (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    {φ : Test k I P}

def Ball (O : Subring P) (φ : Test k I P) :=
  (∀ x : I → P, (∀ i, x i ∈ O) → φ.val x = 1) ∧
  (∀ x : I → P, ¬ (∀ i, x i ∈ O) → φ.val x = 0)

omit [CharZero P] [Fintype I] [DecidableEq I] [IsTopologicalRing P] in
theorem Ball.one (ball : Ball O φ) : φ.val 0 = 1 := ball.1 _ (fun _ => O.zero_mem)

omit [DecidableEq I] [CharZero P] in
theorem SelfDual.fixed (h : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O) (ball : Ball O φ) :
    Theta.Fixed (lattice O) (op lc) φ := by
  intro l hl
  obtain ⟨u,y,rfl⟩ := Sp.split l
  have hy (i : I) : y i ∈ O := hl (.inr i)
  have hu (i : I) : u i ∈ O := hl (.inl i)
  apply Subtype.ext
  funext x
  unfold op
  rw [apply_pair,zero_add]
  by_cases hx : ∀ i, x i ∈ O
  · have mem : u ⬝ᵥ (x - (2:P)⁻¹ • y) ∈ O :=
      O.sum_mem (fun i _ => O.mul_mem (hu i) (O.sub_mem (hx i) (O.mul_mem half (hy i))))
    rw [h.integral _ mem,Units.val_one,one_mul,ball.1 x hx,
      ball.1 (x-y) (fun i => O.sub_mem (hx i) (hy i))]
  · have nm : ¬ (∀ i, (x-y) i ∈ O) := by
      intro e
      apply hx
      intro i
      simpa only [Pi.sub_apply,sub_add_cancel] using O.add_mem (e i) (hy i)
    rw [ball.2 _ nm,mul_zero,ball.2 x hx]

variable {Z : Type} [AddCommGroup Z] [Module k Z] {u : Vec I P → Z ≃ₗ[k] Z} {z : Z}

omit [CharZero P] [Fintype I] [DecidableEq I] [IsTopologicalRing P] in
theorem Ball.reflect (ball : Ball O φ) (x : I → P) : φ.val (-x) = φ.val x := by
  by_cases h : ∀ i, x i ∈ O
  · rw [ball.1 x h,ball.1 (-x) (fun i => O.neg_mem (h i))]
  have e : ¬ (∀ i, (-x) i ∈ O) := fun h' => h fun i => by
    simpa only [Pi.neg_apply,neg_neg] using O.neg_mem (h' i)
  rw [ball.2 x h,ball.2 (-x) e]

theorem SelfDual.intertwiner (h : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O) (ball : Ball O φ)
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (b : Theta.Law (phase ψ) u)
    (hz : Theta.Fixed (lattice O) u z) :
    ∃! T : Test k I P →ₗ[k] Z, T φ = z ∧ Theta.Intertwines (op lc) u T := by
  have nz : φ ≠ 0 := fun e => zero_ne_one (e ▸ ball.one)
  exact Theta.extend (law lc) b h.separates (h.fixed lc half ball) nz (cyclic lc nt nz) hz

end
end ACSP.Sp.Parameter
