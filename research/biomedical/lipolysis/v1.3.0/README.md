# 지방분해 모형에서 빠른 아실기 전이가 디아실글리세롤 농도에 미치는 효과

v1.3.0 · Eliaš 등, arXiv §5.3 및 출판본 식 (50)–(53)

지방세포의 아실기 전이(transacylation)가 빠를 때 디아실글리세롤(diacylglycerol, DG)의 농도 $q$를 얼마나 정확히 예측할 수 있는지 다룬다. 원문의 두 항에 $\kappa^{-3/2}$에 해당하는 세 번째 항을 추가했다. 기질이 양으로 유지되는 구간에서는 초기의 빠른 변화가 지나간 뒤 농도의 절대오차가 $O(\kappa^{-2})$이다. [원문 식 (5.16)–(5.19)](https://arxiv.org/html/2209.06667v1#S5.SS3) · [출판본 식 (50)–(53)](https://pmc.ncbi.nlm.nih.gov/articles/PMC10404580/#Equ50)

## 새 항과 부호

$K,L,V>0$을 고정한다. $m(s)=s/(K+s)$이고 프라임은 기질 농도 $s$에 대한 도함수다. $\varepsilon=1/\sqrt\kappa$, $A=\sqrt{m/(2V)}$로 두면 다음과 같다.

$$q=\varepsilon A+\varepsilon^2 B+\varepsilon^3 C+O(\varepsilon^4),\qquad
 B=-\frac14+\frac{m'}{16LV},$$

$$C=\frac{A^2-B-2B^2}{4A}-\frac{m'B}{8LVA}+\frac{m m''}{128L^2V^2 A}.$$

원문 식 (5.17)의 마지막 등식과 출판본 식 (51)은 $m'$ 앞에 음의 부호를 쓴다. 두 판본 모두 다음 농도 공식에는 양의 부호가 들어 있다. 실제로 원문 속도식의 선도항 $\dot s=-m/2$를 대입하면 $A'\dot s=-m'A/4$이고, $-LVA(1+4B)=-m'A/4$에서 양의 부호가 결정된다. 원문의 최종 두 항 식 (5.19) 및 출판본 식 (53)과 일치한다. 세 번째 항 $C$와 아래의 오차 증명이 이번 추가 결과다. [출판본 식 (51)](https://pmc.ncbi.nlm.nih.gov/articles/PMC10404580/#Equ51) · [출판본 식 (53)](https://pmc.ncbi.nlm.nih.gov/articles/PMC10404580/#Equ53)

## 오차가 보장되는 구간

원래 미분방정식의 해를 따라 $s\in[s_-,s_+]\subset(0,\infty)$, $Q=q/\varepsilon\ge0$라고 하자. 식은 $\dot s=-m+VQ^2$ 및 $\varepsilon\dot Q=L[m-V(\varepsilon Q/(1+\varepsilon Q)+2Q^2)]$이다. 근사 곡선 $H=A+\varepsilon B+\varepsilon^2 C$의 잔차 $R$을 식의 좌변에서 우변을 뺀 값으로 정의한다. 이때 미분은 $\dot s=-m+VH^2$로 계산한다. $A,B,C$를 대입하면 0차, 1차, 2차 계수가 모두 사라진다. 고정된 기질 구간에서 계수와 도함수는 유계이고, 충분히 작은 $\varepsilon$에 대해 $1+\varepsilon H\ge1$, $H\ge\min A/2$이다. 따라서 $|R|\le D_0\varepsilon^3$인 상수 $D_0$가 존재한다.

실제 기질 $s(t)$에서 $e(t)=Q(t)-H(s(t))$라고 두면 $\varepsilon\dot e=-k e-R$가 정확히 성립한다. 여기서

$$k=V(Q+H)(2L+\varepsilon H')+\frac{LV\varepsilon}{(1+\varepsilon Q)(1+\varepsilon H)}.$$

$H'$는 위 구간에서 균일 유계이므로 작은 $\varepsilon$에서는 $k\ge\lambda=VL\min A/2>0$이다. 양변에 $2e$를 곱하고 $2|eR|\le\lambda e^2+R^2/\lambda$를 적용해 시간 $t_0\le t$에서

$$e(t)^2\le e^{-\lambda(t-t_0)/\varepsilon} e(t_0)^2+
(1-e^{-\lambda(t-t_0)/\varepsilon})(D_0\varepsilon^3/\lambda)^2$$

를 얻는다. 원문의 초기조건 $q(t_0)=0$이면 $e(t_0)$는 유계다. 예컨대 $0<\varepsilon<1$에서 $t-t_0\ge(6/\lambda)\varepsilon\log(1/\varepsilon)$이면 $|e(t)|=O(\varepsilon^3)$이며, 원래 농도 오차는 여기에 $\varepsilon$을 곱한 값이다. 기질이 0으로 접근할 때에는 $A$의 양의 하한이 사라진다. 이때까지 유효한 균일 근사와 실제 지방세포에서의 검증은 남아 있다.

## 재현 범위

FastTransfer.lean은 계수 $B,C$의 유일성, 정확한 오차방정식, 미분부등식으로부터의 추적 오차를 Lean 커널로 검증한다. 고정된 기질 구간에서의 균일 잔차 추정은 위의 테일러 전개로 증명했다. check_expansion.py는 원래 유리식에서 직접 미분해 세 계수가 사라지는지 확인한다. 이어 $s(0)=1$, $q(0)=0$에서 원래 미분방정식을 Radau와 DOP853으로 각각 적분해, 같은 기질 농도를 지나는 순간의 DG 값을 비교한다. 두 모수 조합과 네 가지 $\varepsilon$을 사용하며 결과는 verification.log에 있다.

공식 PR #194699의 등록 명제는 원문 보조정리 4.1의 농도 상한이다. 이 파일은 §5.3의 별도 보충 증명이다. 실행하려면 고정된 formal-conjectures 프로젝트와 Python의 NumPy, SciPy, SymPy가 필요하다. [기존 공식 PR](https://github.com/lefttosolve2/open-math-agents/pull/194699)

```sh
sh verify.sh /absolute/path/to/formal-conjectures
```
