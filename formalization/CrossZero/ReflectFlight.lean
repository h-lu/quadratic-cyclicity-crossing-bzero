module

public import CrossZero.DulacLaw

@[expose] public section

/-! Reflection and reversal of time exchange the two genuine first hits. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle

def rev (p : Params) : Params := (p.B,p.k,-p.α,-p.b,-p.δ)
@[simp] lemma rev_rev (p : Params) : rev (rev p) = p := by
  simp [rev,Params.B,Params.k,Params.α,Params.b,Params.δ]
@[simp] lemma rev_ref (d : ℝ) : rev (ref d) = ref d := by
  simp [rev,Params.B,Params.k,Params.α,Params.b,Params.δ,ref,base]
@[fun_prop] lemma rev_smooth {n : ℕ∞ω} : ContDiff ℝ n rev := by
  unfold rev Params.B Params.k Params.α Params.b Params.δ; fun_prop

lemma rev_tends (d : ℝ) : Tendsto rev (𝓝 (ref d)) (𝓝 (ref d)) := by
  simpa using (rev_smooth (n := 1)).continuous.tendsto (ref d)

lemma rev_tip (d : ℝ) :
    Tendsto (fun z : Params × ℝ => (rev z.1,z.2)) (𝓝 (tip d)) (𝓝 (tip d)) :=
  ((rev_tends d).comp (show Tendsto Prod.fst (𝓝 (tip d)) (𝓝 (ref d)) from continuousAt_fst))
    |>.prodMk_nhds continuousAt_snd

variable {p : Params} {γ : ℝ → Plane} {s T Q σ : ℝ} {z : Plane}

lemma reflect_deriv (hd : HasDerivAt γ ((σ • p.field).eval (γ s)) s) :
    HasDerivAt (Params.reflect ∘ γ) (((-σ) • (rev p).field).eval (Params.reflect (γ s))) s := by
  have hx := (deriv_x hd).neg
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
  apply (hx.prodMk hy).congr_deriv
  simp only [QuadField.eval_smul,Params.field,Y_eval,Params.reflect,rev,
    Params.B,Params.k,Params.α,Params.b,Params.δ,q,Prod.smul_fst,ContinuousLinearMap.coe_snd',smul_eq_mul]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma reflect_hit (h : FirstHit (σ • p.field) (upperTurn p.δ Q) Bottom T z) :
    FirstHit ((-σ) • (rev p).field) (upperTurn (rev p).δ Q) Bottom T z := by
  obtain ⟨hT,hz,γ,hγ,h0,h1,hn⟩ := h
  refine ⟨hT,hz,Params.reflect ∘ γ,fun t ht => reflect_deriv (hγ t ht),?_,?_,?_⟩
  · simp [h0,Params.reflect,upperTurn,neg_div,show (rev p).δ = -p.δ from rfl]
  · simp [h1,Params.reflect,hz.1,show (0,z.2) = z from Prod.ext hz.1.symm rfl]
  · intro t ht h
    exact hn _ ht ⟨neg_eq_zero.mp h.1,h.2⟩

lemma reflect_shot (p : Params) (σ Q : ℝ) : p.shot σ Q = (rev p).shot (-σ) Q := by
  by_cases h : Reaches (σ • p.field) (upperTurn p.δ Q) Bottom
  · exact (reflect_hit h.spec).eq_hit.symm
  have hn : ¬ Reaches ((-σ) • (rev p).field) (upperTurn (rev p).δ Q) Bottom := by
    intro h'
    exact h (by simpa using (reflect_hit h'.spec).reaches)
  rw [Params.shot,Params.shot,hit,hit,dite_eq_right h,dite_eq_right hn]

theorem FR_eq (p : Params) : p.FR = (rev p).FL := by
  ext Q
  rw [Params.FR,Params.FL,Params.arrival,Params.arrival,reflect_shot,neg_neg]

theorem Closes.rev (h : Closes p Q) : Closes (rev p) Q := by
  obtain ⟨Γ,hΓ,he⟩ := h
  have hq : q '' (Params.reflect '' Γ) = q '' Γ := by rw [image_image]; rfl
  refine ⟨Params.reflect '' Γ, ?_, by rwa [Qmax,hq]⟩
  obtain ⟨γ,T,hT,hd,hp,rfl,t,ht⟩ := hΓ
  let η := fun s => Params.reflect (γ (-s))
  refine ⟨η,T,hT,?_,?_,?_, -t,?_⟩
  · intro s
    have hs : HasDerivAt (fun r => γ (-r)) (((-1:ℝ) • p.field).eval (γ (-s))) s := by
      rw [QuadField.eval_smul]
      exact (hd (-s)).scomp s (hasDerivAt_id' s).neg
    simpa only [neg_neg,one_smul] using! reflect_deriv (p := p) (σ := -1) hs
  · intro s
    unfold η
    rw [show -(s+T) = -s-T by ring]
    exact congrArg Params.reflect (by simpa using (hp (-s-T)).symm)
  · ext w
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨-s,by simp [η]⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,mem_range_self (-s),rfl⟩
  · intro h'
    apply ht
    simpa [η,Params.reflect] using congrArg Params.reflect h'

end CrossZero.Saddle
