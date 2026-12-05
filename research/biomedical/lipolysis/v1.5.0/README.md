# 지방분해 모형에서 지방산 방출 시각 예측

Eliaš 등의 세포 내 지방분해 모형에서 중성지방(triacylglycerol, TG)만 있는 초기 상태 $s(0)=1$, $q(0)=0$, $f(0)=0$를 사용한다. $q$는 디아실글리세롤(diacylglycerol, DG), $f$는 방출된 유리지방산(fatty acid, FA)의 무차원 농도다. 최종 지방산의 $1-\eta$가 방출되는 시각을 $T_\eta$로 쓴다. 원문 그림 4의 지방산 50% 방출 시간은 $\eta=1/2$에 해당한다. [원문 식 (2.2)–(2.4)](https://arxiv.org/html/2209.06667v1#S2.E2) · [§3 그림 4](https://arxiv.org/html/2209.06667v1#S3.F4) · [§5.3](https://arxiv.org/html/2209.06667v1#S5.SS3)

## 유한한 반응률에서의 오차

$K,L,V>0$와 아실기 전이율 $\kappa>0$, $0<\eta<1$에서 방출 시각은 유일하다. $a=\min\{1/[2(K+1)],LV/(1+2L)\}$, $D=1/(2L)+V(K+1)$로 두면
$$
\left|T_\eta-\left[2(1-\eta)+2K\log(1/\eta)\right]\right|
\le \frac{2D}{a\sqrt{KV\kappa}}\left(\frac1{\sqrt\eta}-1\right).
$$
원래 초기조건에서 적용할 수 있어 중간 농도를 측정할 필요가 없다. $K=L=V=1$의 50% 방출 시각은 $\kappa\to\infty$에서 $1+2\log2\simeq2.38629$로 간다. $\kappa=4096$에서는 원 방정식으로 계산한 시각이 2.35359였고, 오차 0.03270은 정리의 상한 0.12945 안에 들어갔다. 모든 시간은 원문의 무차원 시간이다.

## 마지막 지방산이 방출되는 구간

$M>0$를 고정하고 남은 지방산 비율이 $\eta=M/\kappa$에 도달하는 시각을 본다. 위 부등식은 모든 $\kappa>M$에서
$$
\left|T_{M/\kappa}-2K\log\kappa-(2-2K\log M)\right|
\le \frac{2M}{\kappa}+\frac{2D}{a\sqrt{KVM}}
$$
를 준다. 따라서 $T_{M/\kappa}/\log\kappa\to2K$이다. 이 시각에는 $s+q/(2L)=M/\kappa$이므로 TG와 DG는 모두 $1/\kappa$ 규모 이하이다. 앞서 얻은 고갈기 방정식에 들어갈 시각의 선도계수를 정한 결과다. 진입 시각의 유한 보정값과 그때의 개별 TG·DG 농도를 $O(\kappa^{-2})$까지 예측하는 문제는 남아 있다. [앞선 고갈 구간 추적 정리](https://github.com/dr-jun/open-math-agents/blob/e0b3c0c9d8bc6a19654a8055f83715a24f1bbee3/research/biomedical/lipolysis/v1.4.0/Physical.lean)

## 원 방정식에서의 유도

$z=s+q/(2L)=1-f/2$로 두면 $z'=-(m_1(s)+Vm_2(q))/2$이다. 여기서 $m_1(s)=s/(K+s)$, $m_2(q)=q/(1+q)$이다. TG 변화율 $V\kappa q^2-m_1(s)$가 양의 상수를 위로 넘으려는 지점에서는 DG가 감소하고 TG가 증가한다. 두 효과 모두 이 변화율을 내리므로 TG만 있는 초기 상태에서는 $V\kappa q^2\le m_1(s)$가 유지된다. 특히 $\sqrt{KV\kappa}\,q\le\sqrt{z}$이다. $z$는 양수이고 $-z'\ge az$이므로 모든 중간값을 정확히 한 번 지난다.

$E=t+2(K\log z+z)$로 두면 $z-(K+z)m_1(s)=K(z-s)/(K+s)$이다. 이 식과 DG 상계로 $|E'|\sqrt z\le D/\sqrt{KV\kappa}$를 얻는다. $1/\sqrt z$의 미분은 $a/(2\sqrt z)$ 이상이므로 시간에 대해 적분하면 주장한 오차가 나온다. 전역 비음수 해의 존재는 원문의 보조정리 2.1과 양의 분모를 갖는 원 방정식에서 따른다. Lean은 주어진 비음수 해에 대해 도달 시각의 존재·유일성 및 극한을 증명한다.

## 재현

Source.lean부터 ModelLimit.lean까지 순서대로 컴파일한다. verify.sh는 기존 공식 PR의 등록 증명 해시와 저장소 린트를 확인하고, 새 정리 10개와 등록 증명의 공리를 검사한다. check_time.py는 원래 TG·DG·FA 변수와 변환된 두 변수를 서로 다른 적분기로 풀어 열 가지 방출 시각을 대조한다. Mathlib가 설치된 formal-conjectures 커밋 9097e2f90e66, open-math-agents의 tools/lint.py와 data/catalog.json, Python과 SciPy가 필요하다. [공식 PR의 실제 변경 파일](https://github.com/lefttosolve2/open-math-agents/pull/194699/files)

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
