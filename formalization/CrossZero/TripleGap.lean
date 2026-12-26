module

public import CrossZero.TripleLift

@[expose] public section

/-! Even at arbitrarily small tilt, the ratio of the difference
of the saddle exponents to the scaled tilt has a positive limit. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}
open Horizontal Center
variable {k T c : ℝ} {Y : ι → Data} {y : Data} {A G : ℝ}

variable {J N : ℕ} {v : ℝ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}

variable {t l : ℝ} {z : Zoom} {Z : ι → Zoom} {q : Settings}
open Peak
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

namespace ScaleData

variable (s : ScaleData F P h K d a k)
include s

lemma slow_ratio : Tendsto (fun i => (P i).b/(P i).α) F (𝓝 (-1)) := by
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hg := s.B.sub (continuousAt_Bstar_zero.tendsto.comp s.small_k)
  have ht := (hg.mul s.skew_limit).sub (hq.tendsto.comp s.small_k)
  have he : q₀ 0 = 1 := by norm_num [q₀]
  rw [Bstar_zero,_root_.sub_zero,zero_mul,he,zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [s.pick] with i hi
  have ho := hi.odd
  rw [Params.signedPhase] at ho
  dsimp only [Function.comp_apply]
  rw [eq_div_iff hi.pos.ne']
  linear_combination -ho

lemma drift_ratio : Tendsto (fun i => (P i).δ/((P i).α/h i)) F (𝓝 0) := by
  have hg := s.B.sub (continuousAt_Bstar_zero.tendsto.comp s.small_k)
  have ht := (((hg.mul_const d).mul s.gain_limit).mul s.small)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [s.pick,s.positive] with i hi hh
  have ha := hi.pos
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (div_pos ha hh),div_div_eq_mul_div,
    div_le_iff₀ ha]
  apply (mul_le_mul_of_nonneg_right hi.drift hh.le).trans
  simp only [Params.signedPhase,Function.comp_def]
  exact le_of_eq (by ring)

end ScaleData

lemma ratios (s : ScaleData F P h K d a (-1)) (c : ℝ)
    (hl : Tendsto (Peak.family c L h P) F (𝓝 (0,q,0)))
    (hq : q.a = a) (hk : q.k = -1) (hd : q.δ = 0)
    (hm : Tendsto (fun i => h i/L i) F (𝓝 m)) :
    Ratios F (Peak.family c L h P) (tiltOf P h) q 1 a := by
  refine ⟨hl,hk,hd,hq.trans (one_mul _).symm,s.tilt_pos,s.tilt,?_,⟨-1*m,?_⟩,s.drift_ratio⟩
  · exact tendsto_const_nhds.congr' (s.tilt_pos.mono fun _ hi => (div_self hi.ne').symm)
  refine (s.slow_ratio.mul hm).congr' ?_
  filter_upwards with i
  simp only [family,scaleZ,Settings.b,tiltOf,div_div_eq_mul_div]
  ring

lemma remote_end (f : Shot w c v a J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),remote a (-1),(0:ℝ)), 0 < f.endpoint z := by
  apply (Shot.endpoint_c (p := remote a (-1)) rfl rfl f).continuousAt.eventually
  apply lt_mem_nhds
  change 0 < f.endpoint (0,remote a (-1),0)
  rw [Shot.endpoint,Shot.starY,w.reduced_zero (Nat.succ_pos _)]
  simp [leading,remote,Settings.m,Settings.g]

end CrossZero.Realization
