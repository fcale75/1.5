import ACSP.ThetaFirstEdge

/-! # Composition of the actions on first cohomology

For a : L → t_*L followed by b : L → u_*L the composite lift goes
to t_*u_*L. Thus the morphism of schemes is u ≫ t. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}

set_option maxHeartbeats 800000

variable {u : Y ⟶ Y} {R : ShortComplex Y.Modules}

def composeTheta (a : L ⟶ (Scheme.Modules.pushforward t).obj L)
    (b : L ⟶ (Scheme.Modules.pushforward u).obj L) :
    L ⟶ (Scheme.Modules.pushforward (u ≫ t)).obj L :=
  a ≫ (Scheme.Modules.pushforward t).map b ≫ (Scheme.Modules.pushforwardComp u t).hom.app L

theorem composeTheta_square {N : Y.Modules} {a : L ⟶ (Scheme.Modules.pushforward t).obj L}
    {b : L ⟶ (Scheme.Modules.pushforward u).obj L}
    {c : N ⟶ (Scheme.Modules.pushforward t).obj N}
    {d : N ⟶ (Scheme.Modules.pushforward u).obj N} (f : L ⟶ N)
    (ha : a ≫ (Scheme.Modules.pushforward t).map f = f ≫ c)
    (hb : b ≫ (Scheme.Modules.pushforward u).map f = f ≫ d) :
    composeTheta a b ≫ (Scheme.Modules.pushforward (u ≫ t)).map f =
      f ≫ composeTheta c d := by
  let H := Scheme.Modules.pushforward t
  let K := Scheme.Modules.pushforward u
  let e := (Scheme.Modules.pushforwardComp u t).hom
  unfold composeTheta
  rw [Category.assoc,Category.assoc,← e.naturality]
  change a ≫ H.map b ≫ H.map (K.map f) ≫ e.app N = _
  rw [← Category.assoc (H.map b),← H.map_comp,hb,H.map_comp,Category.assoc,
    ← Category.assoc a,ha,Category.assoc]

def composeExtension (a : R ⟶ R.map (Scheme.Modules.pushforward t))
    (b : R ⟶ R.map (Scheme.Modules.pushforward u)) :
    R ⟶ R.map (Scheme.Modules.pushforward (u ≫ t)) where
  τ₁ := composeTheta a.τ₁ b.τ₁
  τ₂ := composeTheta a.τ₂ b.τ₂
  τ₃ := composeTheta a.τ₃ b.τ₃
  comm₁₂ := composeTheta_square R.f a.comm₁₂ b.comm₁₂
  comm₂₃ := composeTheta_square R.g a.comm₂₃ b.comm₂₃

variable {k : Type} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}

theorem translatedQuotient_comp (a : R ⟶ R.map (Scheme.Modules.pushforward t))
    (b : R ⟶ R.map (Scheme.Modules.pushforward u)) (ht : t ≫ q = q) (hu : u ≫ q = q)
    (x : sectionQuotient q R) :
    translatedQuotient hu b (translatedQuotient ht a x) =
      translatedQuotient (show (u ≫ t) ≫ q = q by rw [Category.assoc,ht,hu])
        (composeExtension a b) x := by
  obtain ⟨v,rfl⟩ := (onSections q R.g ⊤).range.mkQ_surjective x
  rw [translatedQuotient_mk,translatedQuotient_mk]
  exact translatedQuotient_mk hu b (a.τ₃.app ⊤ v)

variable [CharP k 2] {o : Y} {s : Y ⟶ Y} (E : Atlas Y s o) (van : affineAcyclic L)

theorem thetaOnFirst_comp [IsIso t] [IsIso u] (a : L ⟶ (Scheme.Modules.pushforward t).obj L)
    (b : L ⟶ (Scheme.Modules.pushforward u).obj L) (ht : t ≫ q = q) (hu : u ≫ q = q)
    (x : firstCohomology q E L) :
    thetaOnFirst q E van b hu (thetaOnFirst q E van a ht x) =
      thetaOnFirst q E van (composeTheta a b) (by rw [Category.assoc,ht,hu]) x := by
  let e := firstIdentification q E L van
  let h : (u ≫ t) ≫ q = q := by rw [Category.assoc,ht,hu]
  change e.symm (translatedQuotient hu (extendTheta b)
    (e (e.symm (translatedQuotient ht (extendTheta a) (e x))))) =
    e.symm (translatedQuotient h (extendTheta (composeTheta a b)) (e x))
  rw [e.apply_symm_apply,translatedQuotient_comp,
    translatedQuotient_independent h (composeExtension (extendTheta a) (extendTheta b))
      (extendTheta (composeTheta a b)) rfl]

section
variable (q) (L)

def scalarTheta (c : k) : L ⟶ (Scheme.Modules.pushforward (𝟙 Y)).obj L :=
  scalarMap q L c ≫ (Scheme.Modules.pushforwardId Y).inv.app L

omit [CharP k 2] in
theorem scalarTheta_square {N : Y.Modules} (c : k) (f : L ⟶ N) :
    scalarTheta L q c ≫ (Scheme.Modules.pushforward (𝟙 Y)).map f =
      f ≫ scalarTheta N q c := by
  have h : scalarMap q L c ≫ f = f ≫ scalarMap q N c := by
    ext U x
    exact f.app_smul (scalars q U c) x
  rw [scalarTheta,scalarTheta,Category.assoc,← (Scheme.Modules.pushforwardId Y).inv.naturality]
  change scalarMap q L c ≫ f ≫ _ = _
  rw [← Category.assoc,h,Category.assoc]

def scalarExtension (R : ShortComplex Y.Modules) (c : k) :
    R ⟶ R.map (Scheme.Modules.pushforward (𝟙 Y)) where
  τ₁ := scalarTheta R.X₁ q c
  τ₂ := scalarTheta R.X₂ q c
  τ₃ := scalarTheta R.X₃ q c
  comm₁₂ := scalarTheta_square _ q c R.f
  comm₂₃ := scalarTheta_square _ q c R.g
end

omit [CharP k 2] in
theorem translatedQuotient_scalar (c : k) (x : sectionQuotient q R) :
    translatedQuotient (Category.id_comp q) (scalarExtension q R c) x = c • x := by
  obtain ⟨v,rfl⟩ := (onSections q R.g ⊤).range.mkQ_surjective x
  rw [translatedQuotient_mk,← map_smul]
  rfl

theorem thetaOnFirst_scalar (c : k) (x : firstCohomology q E L) :
    thetaOnFirst q E van (scalarTheta L q c) (Category.id_comp q) x = c • x := by
  let e := firstIdentification q E L van
  change e.symm (translatedQuotient (Category.id_comp q)
    (extendTheta (scalarTheta L q c)) (e x)) = _
  rw [translatedQuotient_independent (Category.id_comp q)
      (extendTheta (scalarTheta L q c)) (scalarExtension q (resolutionOne L) c) rfl,
    translatedQuotient_scalar,map_smul,e.symm_apply_apply]

theorem thetaOnFirst_congr [IsIso t] [IsIso u] (a : L ⟶ (Scheme.Modules.pushforward t).obj L)
    (b : L ⟶ (Scheme.Modules.pushforward u).obj L) (ht : t ≫ q = q) (hu : u ≫ q = q)
    (e : t = u) (eq : (e ▸ a) = b) :
    thetaOnFirst q E van a ht = thetaOnFirst q E van b hu := by
  subst u
  subst b
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech

