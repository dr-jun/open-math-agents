# 세포외기질 분해가 빠를 때의 종양 침윤파 속도

Colson 등의 종양 침윤 모형에서 전선 앞의 무차원 세포외기질(extracellular matrix, ECM) 밀도 $d$를 $0<d<1$로 고정한다. $c_*(\kappa,d)$는 기질 분해율 $\kappa$에서 진행파가 존재하는 속도들의 하한이다. 다음 극한을 원래 진행파 정의에서 Lean으로 증명했다.

$$\lim_{\kappa\to\infty}(\log\kappa)^2\,[2-c_*(\kappa,d)] = \pi^2.$$

따라서 속도 차의 선도항은 $\pi^2/(\log\kappa)^2$이다. 밀도 $d$는 선도계수에 나타나지 않는다. 각 고정 밀도에서의 극한이며, 밀도도 함께 0이나 1로 보내는 극한은 별도 문제다. 특정 초기 종양이 시간에 따라 선택하는 전선 속도와 다음 보정항도 남아 있다. [원 논문 식 (2.11)과 §3.5](https://arxiv.org/html/2107.11106#S3.SS5) · [§5의 후속 질문](https://arxiv.org/html/2107.11106#S5)

## 두 경계가 만나는 이유

이전에 종양세포 밀도가 떨어지는 유한 구간을 따라 원 방정식을 적분해, 정규화한 속도 차의 상극한이 $\pi^2$ 이하임을 얻었다. 이번 증명은 반대 방향을 다룬다. 실제로 존재하는 진행파를 구성해 그 속도 차가 같은 계수에 임의로 가까워질 수 있음을 보인다. [앞선 상계](https://github.com/dr-jun/open-math-agents/blob/1269af7821a02b1e95b6d9b1cff3e33c0a1f90b8/research/biomedical/tumor-invasion/v1.2.0/SpeedLimit.lean)

$x=\log\kappa$, $\tau=e^{-x}$, $0<m<2$, $0<\alpha<\pi$로 둔다. $w=m\alpha/x$, $Q=4-w^2$, $c=\sqrt Q$이다. 변환 좌표 $s\ge0$에서
$$\phi(s)=\frac{\alpha}{x}\log\frac{1+s}{s+\tau}-\frac\alpha2,\qquad p(s)=Q/2+w\tan\phi(s).$$
위상은 $[-\alpha/2,\alpha/2]$에 머문다. 따라서 $p$는 $x\to\infty$일 때 반직선 전체에서 2로 균일하게 수렴한다. 비교함수 $H=1-\exp(-\int_0^s p)$를 파동 구성 정리에 대입한다. $a(s)=(1-d)/(1-d+d\exp(-\kappa s))$일 때 확인할 식은
$$(p-Q/2)^2+Q(1-Q/4)-Q(1-a)-2Hp^2+Hp'\le0.$$

전선 맨 앞 $s\le M\tau$에서는 남은 기질이 $1-a\ge d e^{-M}$를 준다. 뒤쪽 $s\ge u$에서는 $H$가 양의 하한을 갖는다. 중간 구간에서는 $P\le p\le3$으로부터 $H\ge Ps/(1+3s)$를 얻고, $m<P<2$를 고정해 $M$을 충분히 크게, $u$를 충분히 작게 정한다. 그러면
$$H\,\frac{1-\tau}{(1+s)(s+\tau)}\ge m.$$
탄젠트를 미분하면 $-Hp'\ge w^2(1+\tan^2\phi)$가 되어 나머지 양의 두 항의 합을 상쇄한다. 이 세 구간에서 부등식을 만족하면 속도 $c$의 파동이 존재한다. $x^2(2-c)=(m\alpha)^2/(2+c)\to(m\alpha)^2/4$이다. $m\uparrow2$, $\alpha\uparrow\pi$를 취하면 원하는 하극한이 나온다.

## 검증 및 출처

SharpLaw.lean의 sharp_speed_deficit가 최종 정리다. 같은 값에 대한 두 경계, 비교함수의 미분, 파동의 존재까지 커널이 검사한다. MattGaiser가 제출한 파동 구성 보조정리와 공식 명제 파일을 원본 해시 및 라이선스와 함께 포함했다. 원본 명제 파일에는 등록용 미증명 선언이 있다. 최종 정리의 공리는 propext, Classical.choice, Quot.sound 세 가지다. 원 논문의 단조성을 다루는 선행 PR은 별도로 심사 중이다. [공식 변경 파일](https://github.com/lefttosolve2/open-math-agents/pull/187396/files)

check_bounds.py는 서로 다른 네 유한 모수에서 구간산술로 세 구간의 가정을 독립 검산한다. 예를 들어 $d=0.5$, $\log\kappa=50$이면 구성한 파동에 대해 $1.4402<(\log\kappa)^2(2-c)<1.4403$이다. 개별 수치는 구성한 파동에 대한 인증값이다.

formal-conjectures 커밋 9097e2f90e66의 Mathlib 환경과 open-math-agents의 tools/lint.py 및 data/catalog.json, Python의 mpmath가 필요하다.

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
