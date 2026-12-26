module

public import CrossZero.CuspTriple

@[expose] public section

/-! A parameter tangent along the closing equation and a transverse
parameter variation suffice. Both may use a moving height coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open Mixed
variable {x y : Space} {p : Params} {Q : ℝ}

def arc (x : Space) (z : ℝ → Space) (t : ℝ) := jet (unpack (x,z t))

def Rank (x y : Space) : Prop :=
  (∃ z : ℝ → Space, z 0 = y ∧ DifferentiableAt ℝ z 0 ∧
    deriv (fun t => (arc x z t).1) 0 ≠ 0) ∧
   ∃ z : ℝ → Space, z 0 = y ∧ DifferentiableAt ℝ z 0 ∧
    deriv (fun t => (arc x z t).1) 0 = 0 ∧ deriv (fun t => (arc x z t).2.1) 0 ≠ 0

def base (p : Params) : Space := (p.B,p.k,p.α)
def vars (p : Params) (Q : ℝ) : Space := (p.b,p.δ,Q)

lemma unpack_base (p : Params) (Q : ℝ) : unpack (base p,vars p Q) = (p,Q) := rfl

lemma first_identity (h : Solves x y) (v : Space × Space) :
    (fderiv ℝ system (x,y) v).1 = v.1 := by
  have hd := ((system_analytic (v := (x,y)) h.1).differentiableAt (by simp)).hasFDerivAt.fst
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,y)))) v

private lemma components {f : ℝ → Space × Space} {v : Space × Space} {t : ℝ}
    (h : HasDerivAt f v t) :
    v.2 = (deriv (fun s => (f s).2.1) t,deriv (fun s => (f s).2.2.1) t,
      deriv (fun s => (f s).2.2.2) t) := by
  have h₁ := hasFDerivAt_snd.comp_hasDerivAt t h
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt t h₁
  exact Prod.ext (hasFDerivAt_fst.comp_hasDerivAt t h₁).deriv.symm
    (Prod.ext (hasFDerivAt_fst.comp_hasDerivAt t h₂).deriv.symm
      (hasFDerivAt_snd.comp_hasDerivAt t h₂).deriv.symm)

lemma param_column {t : ℝ} (h : Solves x y) {z : ℝ → Space} (he : z t = y)
    (hd : DifferentiableAt ℝ z t) :
    ∃ w : Space, fderiv ℝ system (x,y) (0,w) =
      (0,deriv (fun s => (arc x z s).1) t,deriv (fun s => (arc x z s).2.1) t,
        deriv (fun s => (arc x z s).2.2) t) := by
  subst y
  have hu := ((system_analytic (v := (x,z t)) h.1).differentiableAt (by simp)).hasFDerivAt
  have hh := hu.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd.hasDerivAt)
  exact ⟨deriv z t,Prod.ext (first_identity h _) (components hh)⟩

lemma height_column (h : Solves x y) :
    ∃ w : Space, fderiv ℝ system (x,y) (0,w) =
      (0,0,0,deriv (deriv ((unpack (x,y)).1.D 1)) y.2.2) := by
  obtain ⟨w,hw⟩ := param_column (t := y.2.2) (z := fun s => (y.1,y.2.1,s)) h rfl (by fun_prop)
  change fderiv ℝ system (x,y) (0,w) = (0,deriv ((unpack (x,y)).1.f) y.2.2,
    deriv ((unpack (x,y)).1.D 1) y.2.2,deriv (deriv ((unpack (x,y)).1.D 1)) y.2.2) at hw
  have hc : deriv ((unpack (x,y)).1.f) y.2.2 = 0 := Triple.critical h
  have hd : deriv ((unpack (x,y)).1.D 1) y.2.2 = 0 := h.2.2.2
  rw [hc,hd] at hw
  exact ⟨w,hw⟩

lemma triangular {L : Space × Space →L[ℝ] Space × Space}
    (h : ∀ v, (L v).1 = v.1) {u v w : Space} {a b c d e f : ℝ}
    (hu : L (0,u) = (0,a,b,c)) (hv : L (0,v) = (0,0,d,e))
    (hw : L (0,w) = (0,0,0,f)) (ha : a ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    Function.Surjective L := by
  have all (s : Space) : ∃ t : Space × Space, L t = (0,s) := by
    obtain ⟨r,m,n⟩ := s
    let i := r/a
    let j := (m-i*b)/d
    let k := (n-i*c-j*e)/f
    refine ⟨i • ((0,u) : Space × Space) + j • ((0,v) : Space × Space) +
      k • ((0,w) : Space × Space),?_⟩
    rw [map_add,map_add,map_smul,map_smul,map_smul,hu,hv,hw]
    simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,smul_eq_mul,
      mul_zero,add_zero,Prod.mk.injEq,true_and]
    simp only [i,j,k,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hf]
    exact ⟨trivial,by ring,by ring⟩
  rintro ⟨x,y⟩
  obtain ⟨t,ht⟩ := all (y-(L (x,0)).2)
  exact ⟨(x,0)+t,by rw [map_add,ht];ext <;> simp [h]⟩

lemma Rank.nonsingular (r : Rank x y) (h : Solves x y)
    (hn : deriv (deriv ((unpack (x,y)).1.D 1)) y.2.2 ≠ 0) :
    ∀ v, fderiv ℝ system (x,y) v = 0 → v = 0 := by
  obtain ⟨⟨u,hu,hd,ha⟩,⟨v,hv,hv',he,hb⟩⟩ := r
  obtain ⟨s,hs⟩ := param_column h hu hd
  obtain ⟨t,ht⟩ := param_column h hv hv'
  obtain ⟨w,hw⟩ := height_column h
  rw [he] at ht
  have hi := triangular (first_identity h) hs ht hw ha hb hn
  let L := (fderiv ℝ system (x,y)).toLinearMap
  have hj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hi
  exact fun v hv => hj (hv.trans (map_zero L).symm)

end CrossZero.Cusp
