import ACSP.Prism

/-!
# Translation of the prism and its regularity

The continuity test for a cochain is local constancy after substitution
of any finite list of continuous coordinates. In particular one can
take the coordinate projections of the product of copies of W.
-/
namespace ACSP.Wild
variable {W : Type} {k : Type*} [Field k]

theorem prism_smul (u : W → W) (a : k) (f : List W → k) (xs : List W) :
    prism u (a • f) xs = a * prism u f xs := by
  induction xs generalizing f with
  | nil => simp [prism]
  | cons x xs ih =>
    rw [prism,prism,Pi.smul_apply,smul_eq_mul,mul_sub]
    exact congrArg (_ - ·) (ih (front x f))

theorem prism_zero (u : W → W) (xs : List W) : prism u (0 : List W → k) xs = 0 := by
  simpa using prism_sub u (0 : List W → k) 0 xs

theorem prism_map {u v p : W → W} (eq : ∀ a, p (u a) = v (p a))
    (f : List W → k) (xs : List W) :
    prism u (f ∘ List.map p) xs = prism v f (xs.map p) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    have comm : p ∘ u = v ∘ p := funext eq
    have e : front a (f ∘ List.map p) = front (p a) f ∘ List.map p := rfl
    rw [List.map_cons,prism,prism,e,ih,Function.comp_apply,List.map_cons,
      List.map_cons,eq,List.map_map,List.map_map,comm]

theorem prism_length (u : W → W) (f : List W → k) (xs : List W)
    (h : ∀ ys : List W, ys.length = xs.length + 1 → f ys = 0) : prism u f xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    rw [prism,h _ (by simp),ih (front a f) (fun ys len => h (a :: ys) (by simp [len])),sub_zero]

variable [TopologicalSpace W]

def evaluate {X : Type} (L : List (X → W)) (x : X) : List W :=
  L.map (fun l => l x)

def Smooth (f : List W → k) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (L : List (X → W)), (∀ l ∈ L, Continuous l) →
    IsLocallyConstant (fun x => f (evaluate L x))

variable [Group W] [IsTopologicalGroup W]

theorem prism_smooth {X : Type} [TopologicalSpace X] (u : X → W) (cu : Continuous u)
    (L : List (X → W)) (lc : ∀ l ∈ L, Continuous l) (f : List W → k) (sm : Smooth f) :
    IsLocallyConstant (fun x => prism (u x * ·) f (evaluate L x)) := by
  suffices step : ∀ A : List (X → W), (∀ l ∈ A, Continuous l) →
      IsLocallyConstant (fun x => prism (u x * ·)
        (fun xs => f (evaluate A x ++ xs)) (evaluate L x)) from step [] (by simp)
  induction L with
  | nil => exact fun _ _ => IsLocallyConstant.const 0
  | cons a L ih =>
    intro A cA
    have ca : Continuous a := lc _ List.mem_cons_self
    have cl : ∀ l ∈ L, Continuous l := fun l h => lc l (List.mem_cons_of_mem _ h)
    let M := L.map (fun b x => u x * b x)
    have cm : ∀ m ∈ M, Continuous m := by
      intro m hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact cu.mul (cl b hb)
    have first := sm X (A ++ a :: (fun x => u x * a x) :: M) (by
      intro l hl
      rcases List.mem_append.mp hl with mem|hl
      · exact cA _ mem
      rcases List.mem_cons.mp hl with rfl|hl
      · exact ca
      rcases List.mem_cons.mp hl with rfl|hl
      · exact cu.mul ca
      exact cm l hl)
    have second := ih cl (A ++ [a]) (by
      intro l hl
      rcases List.mem_append.mp hl with mem|hl
      · exact cA _ mem
      exact (List.mem_singleton.mp hl).symm ▸ ca)
    simpa only [evaluate,M,List.map_cons,List.map_append,List.map_nil,List.map_map,
      Function.comp_def,List.append_assoc,List.cons_append,List.nil_append,prism,show ∀ (a : W) (g : List W → k), front a g = (fun l => g (a :: l)) from fun _ _ => rfl, Pi.sub_def]
      using first.sub second

end ACSP.Wild
