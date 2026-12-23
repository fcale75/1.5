import ACSP.HurwitzProductTwo

/-! # A linear retraction along one coordinate

Take a left inverse to all the differences in one variable. Apply
it along every line parallel to that axis. The same left inverse
works for every line, so this commutes with any operator in another
coordinate.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {A B C F k : Type} [Group A] [Group B] [Group C] [Field F] [Field k]
    (ρ : A →* Functions F k ≃ₗ[k] Functions F k) (i : Fin 3)

def Along : Prop :=
  ∃ m : A → (F → k) →ₗ[k] (F → k), ∀ g f x,
    ρ g f x = m g (fun t => f (Function.update x i t)) (x i)

def differences (m : A → (F → k) →ₗ[k] (F → k)) : (F → k) →ₗ[k] (A → F → k) where
  toFun f g := m g f - f
  map_add' x y := by funext g; rw [map_add,Pi.add_apply]; abel
  map_smul' c x := by funext g; rw [map_smul,Pi.smul_apply,smul_sub]; rfl

def retract (P : (A → F → k) →ₗ[k] (F → k)) :
    (A → Functions F k) →ₗ[k] Functions F k where
  toFun f x := P (fun g t => f g (Function.update x i t)) (x i)
  map_add' f h := by
    funext x
    exact congrFun (map_add P (fun g t => f g (Function.update x i t))
      (fun g t => h g (Function.update x i t))) (x i)
  map_smul' c f := by
    funext x
    exact congrFun (map_smul P c (fun g t => f g (Function.update x i t))) (x i)

omit [Field F] in
theorem axis_inverse (axis : Along ρ i) (no : NoFixed ρ) :
    ∃ P : (A → F → k) →ₗ[k] (F → k), ∀ v, retract i P (fun g => diff ρ g v) = v := by
  obtain ⟨m,hm⟩ := axis
  have inj : Function.Injective (differences m) := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    have h (g : A) : m g x = x := sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) g)
    have eq : (fun y : Space F => x (y i)) = 0 := by
      apply no
      intro g
      funext y
      rw [hm]
      simp only [Function.update_self,h]
    change x = 0
    funext t
    exact congrFun eq (fun _ => t)
  obtain ⟨P,hP⟩ := (differences m).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨P,?_⟩
  intro v
  funext x
  let w (t : F) := v (Function.update x i t)
  have eq : (fun g t => diff ρ g v (Function.update x i t)) = differences m w := by
    funext g t
    change ρ g v (Function.update x i t) - w t = m g w t - w t
    rw [hm]
    simp only [Function.update_idem,Function.update_self,w]
  change P (fun g t => diff ρ g v (Function.update x i t)) (x i) = v x
  rw [eq,show P (differences m w) = w from DFunLike.congr_fun hP w]
  simp [w]

variable [Fintype F]

omit [Field F] in
theorem row_expansion (m : (F → k) →ₗ[k] (F → k)) (s : F) :
    ∃ a : F → k, ∀ y : F → k, m y s = ∑ t, a t • y t := by
  classical
  refine ⟨fun t => m (Pi.single t 1) s,?_⟩
  intro y
  have e : m y = ∑ t, y t • m (Pi.single t 1) := by
    have h (t : F) : y t • (Pi.single t 1 : F → k) = Pi.single t (y t) := by
      funext a
      by_cases u : a = t <;> simp [u]
    simp_rw [← map_smul,h]
    rw [← map_sum,Finset.univ_sum_single]
  rw [e,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

omit [Group A] [Field F] in
theorem retract_commutes (σ : B →* Functions F k ≃ₗ[k] Functions F k)
    (j : Fin 3) (axis : Along σ j) (ne : i ≠ j)
    (P : (A → F → k) →ₗ[k] (F → k)) (b : B) (d : A → Functions F k) :
    retract i P (fun a => σ b (d a)) = σ b (retract i P d) := by
  obtain ⟨m,hm⟩ := axis
  funext x
  obtain ⟨c,hc⟩ := row_expansion (m b) (x j)
  let v (s : F) (a : A) (t : F) := d a (Function.update (Function.update x j s) i t)
  have e : (fun a t => σ b (d a) (Function.update x i t)) = ∑ s, c s • v s := by
    funext a t
    rw [hm,Function.update_of_ne ne.symm,hc,Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    change c s • d a (Function.update (Function.update x i t) j s) = c s • v s a t
    rw [Function.update_comm ne]
  rw [hm,hc]
  change P (fun a t => σ b (d a) (Function.update x i t)) (x i) = _
  rw [e,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,Pi.smul_apply]
  change c s • P (v s) (x i) = c s • P (v s) (Function.update x j s i)
  rw [Function.update_of_ne ne]

end
end ACSP.Hurwitz.ProductCohomology
