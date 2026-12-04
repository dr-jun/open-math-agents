import Mathlib

/-!
# 종양 성장 모형의 포화·영압 영역에 필요한 영양 균형

David–Perthame, https://arxiv.org/html/2003.10731, §1 식 (4)와 §4 식 (32).
기존 반례에서 허용한 무성장 농도 구간을 없애고, 무압력 성장률
g(c) = G(0,c)가 허용 농도에서 엄격히 증가한다고 가정한다.

서면 증명. 비어 있지 않은 열린 시공간 원기둥 Q에서 극한 밀도 n=1,
압력 p=0이 거의 모든 점에서 성립한다고 하자. Q 안에 지지된
시험함수로 밀도 방정식을 검사한다. 상수 밀도의 시간 미분은 0이고,
압력이 Q에서 상수이므로 약한 기울기와 세포 유속도 Q에서 0이다.
따라서 g(c)=0이 분포로, 곧 거의 모든 점에서 성립한다.
Q는 양의 측도를 가지므로 g는 실제 영점 a를 갖는다. 엄격한 증가성으로
영점은 유일하며 c=a가 Q에서 거의 모든 점에서 성립한다.
이제 영양 방정식을 Q에 제한하면 시간 미분과 라플라시안이 사라져
H(a) = (cB-a) K(0)을 얻는다. 따라서 유일 영점에서 공급·소비가
일치하지 않는 계에는 이런 열린 원기둥이 존재할 수 없다.

예. H(c)=λc, K(0)=κ, g(c)=c-a, cB=1, λ,κ>0이면 필요한 농도는
a=κ/(λ+κ)이다. λ=κ=1이면 a=1/2이다. a=1/3이면 성장률이 0인
농도에서 소비는 1/3, 공급은 2/3이므로 포화·영압 원기둥은 배제된다.
일치하는 매개변수에서 영역이 실제로 존재하는지와 내부가 빈 양의
측도 집합에서의 거동은 이 논증으로 결정되지 않는다.

아래 Lean 부분의 범위는 영점 유일성과 균형식에서의 대수적 귀결이다.
편미분방정식을 시험함수에 적용하는 부분은 위의 서면 증명이다.
-/
namespace TumorNutrient

theorem unique_growth_zero {g : ℝ → ℝ} {D : Set ℝ}
    (hg : StrictMonoOn g D) {a c : ℝ} (ha : a ∈ D) (hc : c ∈ D)
    (hga : g a = 0) (hgc : g c = 0) : c = a :=
  hg.injOn hc ha (hgc.trans hga.symm)

theorem linear_balance {cB a uptake supply : ℝ} (hu : 0 < uptake)
    (hs : 0 ≤ supply) :
    uptake * a = (cB - a) * supply ↔ a = cB * supply / (uptake + supply) := by
  rw [eq_div_iff (by positivity : uptake + supply ≠ 0)]
  constructor <;> intro h <;> linarith only [h]

example : ¬ ∃ c : ℝ, c - 1/3 = 0 ∧ c = (1 - c) := by
  rintro ⟨c, zero, balanced⟩
  linarith

end TumorNutrient

#print axioms TumorNutrient.unique_growth_zero
#print axioms TumorNutrient.linear_balance
