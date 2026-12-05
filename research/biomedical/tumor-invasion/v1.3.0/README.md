# 기질 분해율이 유한할 때 종양 침윤파가 도달하는 속도

Colson 등의 모형에서 전선 앞쪽의 세포외기질(extracellular matrix, ECM) 밀도를 무차원 값 $0<d<1$로 고정한다. 기질 분해율 $\kappa>0$가 아무리 크더라도 **2보다 느린 진행파가 존재한다.** 그 속도를 명시적으로 구성해 최소 속도 $c_*(\kappa,d)$가 2보다 얼마나 작은지 정량화했다. 모형과 최소 속도의 정의는 원문의 식 (2.11)과 §3.5를 따른다. [원문 §3.5](https://arxiv.org/html/2107.11106#S3.SS5) · [원문 §5](https://arxiv.org/html/2107.11106#S5)

임의의 분할점 $t>0$에서 다음을 둔다. 여기서 $t$는 변환된 파동 프로필의 좌표다.

$$D(t)=\min\{d e^{-\kappa t},\ 8(1-e^{-2t})\},\qquad c_t=\sqrt{4-D(t)}.$$

속도 $c_t$의 파동이 존재하며 $c_*\le c_t<2$이다. 예를 들어 $d=3/4$, $\kappa=1024$이면 $t=0.002766334$를 골라 $c_*<1.988935$를 얻는다. 이 수치는 구성한 파동 속도의 올림값이다. 또한 고정한 $d$마다 다음 하한이 성립한다.

$$\liminf_{\kappa\to\infty}\frac{\kappa}{\log\kappa}(2-c_*(\kappa,d))\ge 4.$$

## 증명

1. 변환된 좌표 $s>0$에서 $a(s)=(1-d)/(1-d+d e^{-\kappa s})$이다. 분모가 1 이하이므로 $1-a(s)\ge d e^{-\kappa s}$이다. 지수형 비교함수 $H(s)=1-e^{-2s}$와 플럭스 $F=HH'-c^2H$를 사용한다.
2. 구성 정리의 미분부등식 $F'\le-c^2a(s)(1-H)$은 정확히 $4-c^2\le8(1-e^{-2s})+c^2(1-a(s))$와 같다. $c=c_t$를 택하면 $3<c^2<4$이다. $s\le t$에서는 우변의 두 번째 항이, $s\ge t$에서는 첫 번째 항이 $D(t)$ 이상이다. 따라서 파동 구성 정리를 적용할 수 있다. 해당 정리는 MattGaiser의 공개 제출본에서 가져왔으며, 원본 파일과 라이선스를 동봉했다. [선행 PR #187396의 실제 증명](https://github.com/lefttosolve2/open-math-agents/pull/187396/files)
3. $0<C<4$를 택하고 $C/4<\theta<1$, $x=\log\kappa$, $t=\theta x/\kappa$로 둔다. 첫 번째 항에 $\kappa/x$를 곱하면 $d\exp((1-\theta)x)/x\to\infty$이다. 둘째 항은 $1-e^{-2t}\ge 2t/(1+2t)$이므로 같은 정규화 후의 하극한이 $16\theta$ 이상이다. $2-c_t=D(t)/(2+c_t)\ge D(t)/4$를 대입하면 충분히 큰 $\kappa$에서 $2-c_*\ge C\log\kappa/\kappa$를 얻는다.

앞선 속도 하한과 결합해도 두 경계의 차수는 다르다. 최소 속도의 정확한 선도항과 특정 초기 종양 분포가 시간에 따라 선택하는 속도는 남아 있다. [앞선 하한의 증명](https://github.com/dr-jun/open-math-agents/blob/1269af7821a02b1e95b6d9b1cff3e33c0a1f90b8/research/biomedical/tumor-invasion/v1.2.0/SpeedLimit.lean)

## 검증

FiniteUpper.lean은 유한 분해율에서의 파동 존재와 속도 상한을, DeficitRate.lean은 정규화한 차이의 하한을 증명한다. verify.sh는 공식 명제와 선행 증명의 Git 해시를 비교하고, 선행 파일의 저장소 린트, Lean 컴파일, 추가 정리의 공리 검사, 네 수치의 구간산술 검산을 실행한다.

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
