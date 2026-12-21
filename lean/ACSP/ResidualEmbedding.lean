import ACSP.LatticeAtTwo

/-! # The two-dimensional residual representation as a subgroup of the two-torsion -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
namespace LatticeAtTwo
variable {O k : Type} [CommRing O] [Field k] (σ : O →+* k)

def image : AddSubgroup (Fin 2 → k) where
  carrier := {x | ∃ v : Fin 2 → O, σ ∘ v = x}
  zero_mem' := ⟨0,funext fun _ => map_zero σ⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v+w,funext fun _ => map_add σ _ _⟩
  neg_mem' := by
    rintro _ ⟨v,rfl⟩
    exact ⟨-v,funext fun _ => map_neg σ _⟩

theorem spans : Submodule.span k (image σ : Set (Fin 2 → k)) = ⊤ := by
  refine top_unique ?_
  rw [← (Pi.basisFun k (Fin 2)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i 1,?_⟩
  funext j
  by_cases h : j = i <;> simp [Pi.basisFun_apply,h]

def lift (x : image σ) : Fin 2 → O := x.property.choose

theorem reduces (x : image σ) : σ ∘ lift σ x = x.val := x.property.choose_spec

theorem matrix_map {S : Type} [CommRing S] (σ : O →+* S) (M : Matrix (Fin 2) (Fin 2) O) (v : Fin 2 → O) :
    σ ∘ (M *ᵥ v) = M.map σ *ᵥ (σ ∘ v) := funext (σ.map_mulVec M v)

theorem stable (M : Matrix (Fin 2) (Fin 2) O) (x : Fin 2 → k) (hx : x ∈ image σ) :
    M.map σ *ᵥ x ∈ image σ := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨M *ᵥ v,matrix_map σ M v⟩

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CharP k 2]

theorem embedding :
    ∃ f : image σ →+ (Fin 2 → ModTwo O), Function.Injective f ∧
      ∀ M : Matrix (Fin 2) (Fin 2) O, ∀ x y : image σ, M.map σ *ᵥ x.val = y.val →
        M.map (modTwo O) *ᵥ f x = f y := by
  obtain ⟨b,hb⟩ := multiplier σ
  let e : (Fin 2 → O) → (Fin 2 → ModTwo O) := fun v => modTwo O ∘ (b • v)
  have eq (v w : Fin 2 → O) : e v = e w ↔ σ ∘ v = σ ∘ w := by
    rw [funext_iff,funext_iff]
    exact forall_congr' fun i => hb (v i) (w i)
  let f : image σ →+ (Fin 2 → ModTwo O) := {
    toFun x := e (lift σ x)
    map_zero' := by
      have h : e (lift σ 0) = e 0 := (eq _ _).mpr (by
        rw [reduces]
        exact funext fun _ => (map_zero σ).symm)
      exact h.trans (by funext i; simp [e])
    map_add' x y := by
      have h : e (lift σ (x+y)) = e (lift σ x + lift σ y) := (eq _ _).mpr (by
        rw [reduces]
        change x.val + y.val = _
        rw [← reduces σ x,← reduces σ y]
        exact funext fun _ => (map_add σ _ _).symm)
      exact h.trans (funext fun i => by simp [e,mul_add]) }
  refine ⟨f,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    rw [← reduces σ x,← reduces σ y]
    exact (eq _ _).mp h
  intro M x y h
  change M.map (modTwo O) *ᵥ (modTwo O ∘ (b • lift σ x)) = e (lift σ y)
  rw [← matrix_map (modTwo O),mulVec_smul]
  exact (eq (M *ᵥ lift σ x) _).mpr (by rw [matrix_map,reduces,reduces,h])

end LatticeAtTwo
end
end ACSP.TwoLines
