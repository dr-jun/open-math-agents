# 지방분해 말기 중성지방과 디아실글리세롤 농도의 오차

세포 내 지방분해 모형에서 아실기 전이(transacylation)가 빨라지면, 디아실글리세롤(diacylglycerol, DG) 두 분자가 반응해 중성지방(triacylglycerol, TG) 한 분자를 재생한다. Eliaš 등의 §5.3 근사에서 TG가 소진되면 선도항이 0이 되어 기존 오차 논증에 쓰인 양의 하한이 사라진다. 이 자료는 TG와 DG가 함께 낮은 농도에 도달한 뒤 두 농도를 모두 예측하는 별도의 극한 방정식과 시간 균일 오차를 증명한다. [원문 §2의 무차원화](https://arxiv.org/html/2209.06667v1#S2) · [원문 §5.3](https://arxiv.org/html/2209.06667v1#S5.SS3)

## 고갈 구간의 방정식

매개변수 $K,L,V>0$를 고정한다. 무차원 아실기 전이율을 $\kappa$라 하고 $\delta=1/\kappa$, $X=\kappa s$, $Y=\kappa q$로 둔다. 물리적 시간 단위의 변경 없이 원문의 무차원 시간 변수를 그대로 사용한다. $s,q$는 각각 원래 모형의 무차원 TG, DG 농도다.

$$
\dot X=-\frac{X}{K+\delta X}+VY^2,\qquad
\dot Y=L\left[\frac{X}{K+\delta X}-V\left(\frac{Y}{1+\delta Y}+2Y^2\right)\right].
$$

분모에 $\delta=0$을 대입한 두 방정식의 해를 $x,y$라 한다. 고갈 구간 시작 시점에서 정확한 농도로 $x(0)=\kappa s(0),\ y(0)=\kappa q(0)$를 초기화한다. 초기의 $\kappa(s(0)+q(0)/L)$가 $\kappa$와 무관한 $M$ 이하이면, **이후 모든 시간**에 다음 부등식이 성립한다.

$$
\left|s-\frac{x}{\kappa}\right|+
\frac{3}{4L}\left|q-\frac{y}{\kappa}\right|
\ \le\ \frac{1}{\kappa^2}\,
\frac{7M^2/(4K^2)+(3/4)V(LM)^2}{\min\{1/(4K),\,LV\}} .
$$

고갈 구간에서 관측 시간이 길어지거나 농도가 0에 접근해도 우변은 그대로다. 또한 초기값을 근사해 넣을 때에는 위 상계와 초기 가중 오차 중 큰 값으로 전체 오차가 제어된다.

## 원래 실험 초기조건에서 언제 적용할 수 있는가

논문의 초기조건 $s(0)=1,\ q(0)=0$ 및 $\kappa\ge 1$을 택한다. 다음 시간부터는 위 정리에 $M=4/3$을 쓸 수 있다.

$$
t\ \ge\ \frac{\log\kappa}{\sigma},\qquad
\sigma=\min\left\{\frac1{4(K+1)},\frac{VL}{1+L}\right\}.
$$

이는 고갈 구간에 들어가는 시간의 보수적 상한이다. 예를 들어 $K=L=V=1$, $\kappa=128$에서 직접 적분한 두 해법은 $\kappa(s+q/L)=4/3$을 처음 지나는 시간이 약 10.352로 일치했다. 이때의 농도로 초기화한 뒤 15 무차원 시간 동안 501개 시점에서 얻은 가중 절대오차의 최댓값은 약 $1.34\times10^{-5}$였다. 같은 경우 모든 시간에 대한 증명된 상계는 $1.09\times10^{-3}$이다.

## 증명의 핵심

비음수 사분면의 두 축에서 벡터장은 안쪽을 향한다. 유리식의 분모가 양수이므로 해는 국소 유일하다. $X+Y/L$의 도함수는 $-V(Y/(1+\delta Y)+Y^2)$이므로 두 농도는 유계이고 해는 모든 양의 시간에 연장된다. 이 관찰은 $\delta=0$인 극한계에도 적용된다.

두 궤적의 차이를 $u=X-x,\ v=(Y-y)/L$로 쓴다. 오차 방정식의 두 전달항에는 같은 비음수 계수 $b=VL(Y+y)$가 나타난다. $D=|u|+3|v|/4$의 오른쪽 도함수에 대해 $D'_+\le-\rho D+R$이고 $\rho=\min\{1/(4K),LV\}$이다. 포화항을 선형식으로 바꾼 오차는 $z/k-z/(k+\delta z)=\delta z^2/[k(k+\delta z)]$이다. 이를 두 반응에 적용하면 $R\le\delta[7M^2/(4K^2)+(3/4)V(LM)^2]$이다. 비교부등식을 적용한 뒤 원래 농도로 환산하면 위의 균일 상계가 나온다. 원래 초기조건의 진입 시간은 $s+3q/(4L)\le e^{-\sigma t}$에서 얻는다.

이 결과는 원문 §5.3에서 별도로 다루지 않은 고갈 구간에 대한 정리다. 초기 농도에서 고갈 구간까지 하나의 명시적 근사식을 얻으려면, 구간 진입 시 두 농도를 독립적으로 예측하고 그 오차가 $O(\kappa^{-2})$인지 확인해야 한다. [앞선 양의 기질 구간 증명](https://github.com/dr-jun/open-math-agents/blob/e7fd5fc2ca23a68accd080da92b916d8322ab8b8/research/biomedical/lipolysis/v1.3.0/README.md)

## 재현

Depletion.lean은 포화 오차와 시간 균일 추적 부등식을, InnerModel.lean은 개별 농도와 한계 궤적의 오차를, Entry.lean은 진입 시각을 증명한다. Physical.lean은 원래 식에서 변수 변환과 최종 농도 오차를 직접 연결한다. Lean 정리는 주어진 구간의 비음수 미분가능 해에 적용된다. 전역 해 존재의 연장 논증은 위 본문에 있다. check_inner.py는 원래 식과 두 재척도화된 식을 각각 적분해 여섯 가지 경우를 비교한다. 공식 PR의 등록 명제는 원문의 보조정리 4.1이며 이번 결과는 §5.3 보충 증명이다. [기존 PR의 변경 파일](https://github.com/lefttosolve2/open-math-agents/pull/194699/files)

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
